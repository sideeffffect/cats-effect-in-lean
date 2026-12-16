"""Scope and type checker for difftest programs (format v1; v0 is a subset).

Spec: wiki/methodology/difftest-program-format.md.
A program that passes `check_prog` cannot raise `TypeError` in the Scala runner
(decision 8: a TypeError is a generator bug). The generator asserts this for each case,
and the shrinker uses it to keep only well-typed candidates.

Types are tuples: ('unit',), ('bool',), ('nat',), ('pair', A, B), ('either', A, B),
('outcome', A), ('fiber', A), ('ref', A), ('deferred', A), ('queue', A) and, for resource
positions only, ('resource', A). Type variables are ('?', n).
Inference is first-order unification (no let-polymorphism; a variable has one type).
"""

MAX_NAT = 9 * 10**15
# Phase 7, track S
SEM_OPS = ('semNew', 'semAcquireN', 'semReleaseN', 'semTryAcquireN', 'semAvailable', 'semCount',
           'semPermit', 'mutexNew', 'mutexLock')
# Phase 7, track A
AC_OPS = ('acOf', 'acEmpty', 'acGet', 'acSet', 'acGetAndSet', 'acModify', 'acUpdate', 'acGetAndUpdate',
          'acUpdateAndGet', 'acEvalModify', 'acEvalUpdate', 'acEvalGetAndUpdate', 'acEvalUpdateAndGet')
# Phase 8, track N4: `IOLocal` op names by operation index (`Prog.lean`: `localOpNames`)
LOCAL_OPS = ('localGet', 'localSet', 'localReset', 'localUpdate', 'localModify', 'localGetAndSet',
             'localGetAndReset')
# Phase 7, track M: `MapRef` op names by operation index (`Prog.lean`: `mrOpNames`)
MR_OPS = ('mrGet', 'mrSet', 'mrGetAndSet', 'mrUpdate', 'mrModify', 'mrTryUpdate', 'mrTryModify', 'mrAccess',
          'mrGetAndUpdate', 'mrUpdateAndGet', 'mrModifyState', 'mrTryModifyState', 'mrUnsetKey', 'mrSetKeyValue',
          'mrGetAndSetKeyValue', 'mrUpdateKeyValueIfSet', 'mrModifyKeyValueIfSet')
MR_FN_OPS = (3, 4, 5, 6, 8, 9, 10, 11, 15, 16)
MR_ARG_OPS = (1, 2, 13, 14)


# Phase 7, track D
DQ_OPS = ('dqOfferBack', 'dqOfferFront', 'dqTryOfferBack', 'dqTryOfferFront', 'dqTakeBack', 'dqTakeFront',
          'dqTryTakeBack', 'dqTryTakeFront', 'dqReverse', 'dqSize', 'dqTryOfferBackN', 'dqTryOfferFrontN',
          'dqTryTakeBackN', 'dqTryTakeFrontN')
PQ_OPS = ('pqOffer', 'pqTryOffer', 'pqTake', 'pqTryTake', 'pqSize', 'pqTryOfferN', 'pqTryTakeN')
DP_COUNT = ('dqTryTakeBackN', 'dqTryTakeFrontN', 'pqTryTakeN')


class TypeErr(Exception):
    pass


# user function id -> (argument type, result type) builder; `f` makes fresh variables
def _fn_sig(fn, f):
    a, b = f(), f()
    table = {
        0: (a, a),
        1: (a, ('unit',)),
        2: (('nat',), ('nat',)),
        3: (('nat',), a),  # raises UserError(n); result type is free
        4: (a, ('pair', a, a)),
        5: (('nat',), ('pair', ('nat',), ('nat',))),
        6: (('bool',), ('bool',)),
        7: (('nat',), ('bool',)),
        8: (('pair', a, b), a),
        9: (('pair', a, b), b),
        # Phase 7, track M: functions on `Option` values (None = left unit, Some v = right v)
        10: (('either', ('unit',), ('nat',)), ('either', ('unit',), ('nat',))),
        11: (('either', ('unit',), a), ('either', ('unit',), a)),
        12: (('either', ('unit',), ('nat',)),
             ('pair', ('either', ('unit',), ('nat',)), ('either', ('unit',), ('nat',)))),
        13: (('either', ('unit',), a), ('pair', ('either', ('unit',), a), ('either', ('unit',), a))),
        14: (('either', ('unit',), ('nat',)), b),  # raises UserError; result type is free
    }
    if fn not in table:
        raise TypeErr(f"unknown user function {fn}")
    return table[fn]


class Checker:
    def __init__(self):
        self.sub = {}
        self.n = 0

    def fresh(self):
        self.n += 1
        return ('?', self.n)

    def resolve(self, t):
        while t[0] == '?' and t in self.sub:
            t = self.sub[t]
        return t

    def zonk(self, t):
        t = self.resolve(t)
        if t[0] == '?':
            return t
        return (t[0],) + tuple(self.zonk(x) for x in t[1:])

    def occurs(self, v, t):
        t = self.resolve(t)
        if t == v:
            return True
        return t[0] != '?' and any(self.occurs(v, x) for x in t[1:])

    def unify(self, a, b, where=""):
        a, b = self.resolve(a), self.resolve(b)
        if a == b:
            return
        if a[0] == '?':
            if self.occurs(a, b):
                raise TypeErr(f"{where}: infinite type")
            self.sub[a] = b
            return
        if b[0] == '?':
            self.unify(b, a, where)
            return
        if a[0] != b[0] or len(a) != len(b):
            raise TypeErr(f"{where}: {self.zonk(a)} vs {self.zonk(b)}")
        for x, y in zip(a[1:], b[1:]):
            self.unify(x, y, where)

    # ------------------------------------------------------------ values

    def val(self, v):
        if not isinstance(v, dict) or 't' not in v:
            raise TypeErr(f"bad value {v!r}")
        t = v['t']
        if t == 'unit':
            return ('unit',)
        if t == 'bool':
            if not isinstance(v.get('v'), bool):
                raise TypeErr("bool literal")
            return ('bool',)
        if t == 'nat':
            n = v.get('v')
            if not isinstance(n, int) or isinstance(n, bool) or not 0 <= n <= MAX_NAT:
                raise TypeErr(f"nat literal {n!r}")
            return ('nat',)
        if t == 'pair':
            return ('pair', self.val(v['a']), self.val(v['b']))
        if t == 'left':
            return ('either', self.val(v['v']), self.fresh())
        if t == 'right':
            return ('either', self.fresh(), self.val(v['v']))
        if t == 'succeeded':
            return ('outcome', self.val(v['v']))
        if t in ('errored', 'canceled'):
            return ('outcome', self.fresh())
        raise TypeErr(f"value tag {t!r} cannot be a literal")

    def atom(self, a, env):
        if isinstance(a, dict) and a.get('t') == 'var':
            b = env.get(a.get('x'))
            if b is None:
                raise TypeErr(f"unbound variable {a.get('x')!r}")
            if b[0] != 'val':
                raise TypeErr(f"{a['x']!r} is a poll, not a value")
            return b[1]
        return self.val(a)

    # ---------------------------------------------------------- programs

    def prog(self, p, env):
        op = p.get('op')
        f = self.fresh
        u = self.unify
        if op == 'pure':
            return self.atom(p['v'], env)
        if op == 'raise':
            return f()
        if op == 'delay':
            arg, res = _fn_sig(p['fn'], f)
            u(arg, self.atom(p['arg'], env) if 'arg' in p else ('unit',), f"delay fn {p['fn']}")
            return res
        if op == 'bind':
            t = self.prog(p['e'], env)
            return self.prog(p['k'], {**env, p['x']: ('val', t)})
        if op == 'seq':
            if not p['ps']:
                raise TypeErr("empty seq")
            t = None
            for q in p['ps']:
                t = self.prog(q, env)
            return t
        if op == 'map':
            arg, res = _fn_sig(p['fn'], f)
            u(arg, self.prog(p['e'], env), f"map fn {p['fn']}")
            return res
        if op == 'handleErrorWith':
            t = self.prog(p['e'], env)
            u(t, self.prog(p['k'], {**env, p['x']: ('val', ('nat',))}), "handleErrorWith")
            return t
        if op == 'attempt':
            return ('either', ('nat',), self.prog(p['e'], env))
        if op == 'uncancelable':
            return self.prog(p['body'], {**env, p['poll']: ('poll',)})
        if op == 'poll':
            if env.get(p['poll']) != ('poll',):
                raise TypeErr(f"{p['poll']!r} is not a bound poll")
            return self.prog(p['e'], env)
        if op == 'onCancel':
            t = self.prog(p['e'], env)
            self.prog(p['fin'], env)
            return t
        if op == 'guaranteeCase':
            t = self.prog(p['e'], env)
            self.prog(p['fin'], {**env, p['x']: ('val', ('outcome', t))})
            return t
        if op in ('canceled', 'cede', 'sleep'):
            return ('unit',)
        if op == 'never':
            return f()
        if op == 'start':
            return ('fiber', self.prog(p['e'], env))
        if op == 'join':
            a = f()
            u(self.atom(p['f'], env), ('fiber', a), "join")
            return ('outcome', a)
        if op == 'cancel':
            u(self.atom(p['f'], env), ('fiber', f()), "cancel")
            return ('unit',)
        if op == 'racePair':
            a, b = self.prog(p['a'], env), self.prog(p['b'], env)
            return ('either', ('pair', ('outcome', a), ('fiber', b)), ('pair', ('fiber', a), ('outcome', b)))
        if op == 'refNew':
            return ('ref', self.atom(p['v'], env))
        if op == 'refGet':
            a = f()
            u(self.atom(p['r'], env), ('ref', a), "refGet")
            return a
        if op == 'refSet':
            u(self.atom(p['r'], env), ('ref', self.atom(p['v'], env)), "refSet")
            return ('unit',)
        if op == 'refModify':
            s = f()
            u(self.atom(p['r'], env), ('ref', s), "refModify")
            arg, res = _fn_sig(p['fn'], f)
            u(arg, s, "refModify arg")
            out = f()
            if p['fn'] == 3:  # raises before it returns; the result shape is never seen
                return out
            u(res, ('pair', s, out), "refModify result")
            return out
        if op == 'deferredNew':
            return ('deferred', f())
        if op == 'deferredGet':
            a = f()
            u(self.atom(p['d'], env), ('deferred', a), "deferredGet")
            return a
        if op == 'deferredComplete':
            u(self.atom(p['d'], env), ('deferred', self.atom(p['v'], env)), "deferredComplete")
            return ('bool',)
        if op == 'async':
            t = f()
            for cb in p['cbs']:
                if cb.get('when') not in ('sync', 'later'):
                    raise TypeErr("callback.when")
                if ('ok' in cb) == ('err' in cb):
                    raise TypeErr("callback needs exactly one of ok/err")
                if 'ok' in cb:
                    u(t, self.val(cb['ok']), "async ok")
            if 'fin' in p:
                self.prog(p['fin'], env)
            return t
        if op == 'case':
            a, b = f(), f()
            u(self.atom(p['on'], env), ('either', a, b), "case")
            t = self.prog(p['lk'], {**env, p['l']: ('val', a)})
            u(t, self.prog(p['rk'], {**env, p['r']: ('val', b)}), "case branches")
            return t
        if op == 'split':
            a, b = f(), f()
            u(self.atom(p['on'], env), ('pair', a, b), "split")
            env2 = {**env, p['a']: ('val', a)}
            env2[p['b']] = ('val', b)
            return self.prog(p['k'], env2)
        # ---- format v1
        if op == 'timeout':
            _ms(p)
            return self.prog(p['e'], env)
        if op == 'timeoutTo':
            _ms(p)
            t = self.prog(p['e'], env)
            u(t, self.prog(p['fb'], env), "timeoutTo fallback")
            return t
        # ---- format v2 (track R)
        if op in ('race', 'raceOutcome', 'both', 'bothOutcome'):
            a, b = self.prog(p['a'], env), self.prog(p['b'], env)
            if op in ('raceOutcome', 'bothOutcome'):
                a, b = ('outcome', a), ('outcome', b)
            return ('either' if op.startswith('race') else 'pair', a, b)
        if op == 'queueNew':
            return ('queue', f())
        if op == 'queueOffer':
            u(self.atom(p['q'], env), ('queue', self.atom(p['v'], env)), "queueOffer")
            return ('unit',)
        if op == 'queueTake':
            a = f()
            u(self.atom(p['q'], env), ('queue', a), "queueTake")
            return a
        if op == 'queueTryTake':
            a = f()
            u(self.atom(p['q'], env), ('queue', a), "queueTryTake")
            return ('either', ('unit',), a)
        if op == 'allocatedCase':
            return self.res(p['res'], env)
        # ---- format v2 (track G)
        if op == 'guarantee':
            t = self.prog(p['e'], env)
            self.prog(p['fin'], env)
            return t
        if op in ('bracket', 'bracketCase', 'bracketFull'):
            aenv = {**env, p['poll']: ('poll',)} if op == 'bracketFull' else env
            a = self.prog(p['acq'], aenv)
            t = self.prog(p['use'], {**env, p['x']: ('val', a)})
            renv = {**env, p['x']: ('val', a)}
            if op != 'bracket':
                renv[p['y']] = ('val', ('outcome', t))
            self.prog(p['rel'], renv)
            return t
        # ---- format v2 (track M)
        if op == 'memoize':
            return ('memo', self.prog(p['e'], env))
        if op == 'memoGet':
            a = f()
            u(self.atom(p['m'], env), ('memo', a), "memoGet")
            return a
        # ---- format v2 (track Res)
        if op in ('rUse', 'rAllocated'):
            a = self.res(p['res'], env)
            return self.prog(p['k'], {**env, p['x']: ('val', a)})
        # ---- format v2 (batch 6.3)
        if op == 'parTraverseN':
            k = p.get('n')
            if not isinstance(k, int) or isinstance(k, bool) or not 1 <= k <= 1000:
                raise TypeErr(f"parTraverseN n {k!r}")
            a = f()
            for x in p['xs']:
                u(self.atom(x, env), a, "parTraverseN element")
            b = self.prog(p['f'], {**env, p['x']: ('val', a)})
            t = ('unit',)
            for _ in p['xs']:
                t = ('pair', b, t)
            return t
        # ---- format v2 (Phase 7, track Q): `qNew` queues are their own type ('queue2', A): the
        # Lean side keeps them as object references, the v1 queue ops take a buffer cell
        if op == 'qNew':
            kinds = ('bounded', 'dropping', 'circularBuffer', 'synchronous', 'unbounded',
                     'boundedConc', 'unboundedConc', 'droppingConc')
            cap = p.get('cap')
            if p.get('kind') not in kinds or not isinstance(cap, int) or isinstance(cap, bool) or not 0 <= cap <= 2**31 - 1:
                raise TypeErr(f"qNew {p.get('kind')!r} {cap!r}")
            if p['kind'] in ('dropping', 'circularBuffer', 'boundedConc', 'droppingConc') and cap == 0:
                raise TypeErr(f"qNew {p['kind']} needs cap >= 1")
            return ('queue2', f())
        if op in ('qOffer', 'qTryOffer'):
            u(self.atom(p['q'], env), ('queue2', self.atom(p['v'], env)), op)
            return ('unit',) if op == 'qOffer' else ('bool',)
        if op in ('qTake', 'qTryTake', 'qSize'):
            a = f()
            u(self.atom(p['q'], env), ('queue2', a), op)
            return a if op == 'qTake' else (('either', ('unit',), a) if op == 'qTryTake' else ('nat',))
        if op == 'qTryTakeN':
            k = p.get('n')
            if not isinstance(k, int) or isinstance(k, bool) or not 0 <= k <= 2**31 - 1:
                raise TypeErr(f"qTryTakeN n {k!r}")
            a = f()
            u(self.atom(p['q'], env), ('queue2', a), op)
            return ('list', a)
        # ---- format v2 (Phase 7, track S): `Semaphore`, `Mutex`
        if op in SEM_OPS:
            if op in ('semNew', 'semAcquireN', 'semReleaseN', 'semTryAcquireN'):
                k = p.get('n')
                if not isinstance(k, int) or isinstance(k, bool) or not 0 <= k <= 1000:
                    raise TypeErr(f"{op} n {k!r}")
            if op == 'semNew':
                return ('sem',)
            if op == 'mutexNew':
                return ('mutex',)
            if op == 'mutexLock':
                u(self.atom(p['m'], env), ('mutex',), op)
                return self.prog(p['e'], env)
            u(self.atom(p['s'], env), ('sem',), op)
            if op in ('semAcquireN', 'semReleaseN'):
                return ('unit',)
            if op == 'semTryAcquireN':
                return ('bool',)
            if op == 'semAvailable':
                return ('nat',)
            if op == 'semCount':
                return ('either', ('nat',), ('nat',))
            return self.prog(p['e'], env)  # semPermit
        # ---- format v2 (Phase 7, track L): CountDownLatch, CyclicBarrier
        if op in ('cdlNew', 'cbNew'):
            k = p.get('n')
            if not isinstance(k, int) or isinstance(k, bool) or not 1 <= k <= 1000:
                raise TypeErr(f"{op} n {k!r}")
            return ('latch',) if op == 'cdlNew' else ('barrier',)
        if op in ('cdlRelease', 'cdlAwait'):
            u(self.atom(p['l'], env), ('latch',), op)
            return ('unit',)
        if op == 'cbAwait':
            u(self.atom(p['b'], env), ('barrier',), op)
            return ('unit',)
        # ---- format v2 (Phase 7, track V): Supervisor
        if op == 'supUse':
            for k in ('aw', 'rs', 'cv'):
                if not isinstance(p.get(k), bool):
                    raise TypeErr(f"supUse {k} {p.get(k)!r}")
            return self.prog(p['k'], {**env, p['x']: ('val', ('sup',))})
        if op == 'supervise':
            u(self.atom(p['s'], env), ('sup',), op)
            return ('fiber', self.prog(p['e'], env))
        # ---- format v2 (Phase 7, track P7D): Dispatcher. A submission future has type
        # ('fut', A); a cancel future ('cfut',) (no cancel action: `dCancel` on it is ill-typed).
        # `dPoll` gives either(unit, either(E, A)) (`pollVal`: E is nat for a user error, unit for a
        # library failure; the generator never reads it).
        if op == 'dUse':
            for k in ('par', 'aw'):
                if not isinstance(p.get(k), bool):
                    raise TypeErr(f"dUse {k} {p.get(k)!r}")
            return self.prog(p['k'], {**env, p['x']: ('val', ('disp',))})
        if op == 'dSubmit':
            u(self.atom(p['d'], env), ('disp',), op)
            return ('fut', self.prog(p['e'], env))
        if op == 'dForget':
            u(self.atom(p['d'], env), ('disp',), op)
            self.prog(p['e'], env)
            return ('unit',)
        if op == 'dCancel':
            u(self.atom(p['f'], env), ('fut', self.fresh()), op)
            return ('cfut',)
        if op == 'dPoll':
            t = self.resolve(self.atom(p['f'], env))
            if t == ('cfut',):
                return ('either', ('unit',), ('either', self.fresh(), ('unit',)))
            a = self.fresh()
            u(t, ('fut', a), op)
            return ('either', ('unit',), ('either', self.fresh(), a))
        # ---- format v2 (Phase 7, track A): AtomicCell. A cell of values of type A has type
        # ('cell', A); `acEmpty` makes a ('cell', nat) (the harness Monoid: empty = 0).
        if op in AC_OPS:
            if op == 'acOf':
                if p.get('k') not in (0, 1) or isinstance(p.get('k'), bool):
                    raise TypeErr(f"acOf k {p.get('k')!r}")
                return ('cell', self.atom(p['v'], env))
            if op == 'acEmpty':
                return ('cell', ('nat',))
            s = f()
            u(self.atom(p['c'], env), ('cell', s), op)
            if op == 'acGet':
                return s
            if op in ('acSet', 'acGetAndSet'):
                u(self.atom(p['v'], env), s, op)
                return ('unit',) if op == 'acSet' else s
            if op in ('acModify', 'acUpdate', 'acGetAndUpdate', 'acUpdateAndGet'):
                arg, res = _fn_sig(p['fn'], f)
                u(arg, s, f"{op} arg")
                if op == 'acModify':
                    out = f()
                    if p['fn'] != 3:  # 3 raises before it returns
                        u(res, ('pair', s, out), f"{op} result")
                    return out
                if p['fn'] != 3:
                    u(res, s, f"{op} result")
                return ('unit',) if op == 'acUpdate' else s
            # eval ops: `e` binds the current value
            t = self.prog(p['e'], {**env, p['x']: ('val', s)})
            if op == 'acEvalModify':
                out = f()
                u(t, ('pair', s, out), op)
                return out
            u(t, s, op)
            return ('unit',) if op == 'acEvalUpdate' else s
        # ---- format v2 (Phase 8, track N4): IOLocal. A local of values of type A has type
        # ('local', A).
        if op == 'localNew':
            return ('local', self.atom(p['v'], env))
        if op in LOCAL_OPS:
            i = LOCAL_OPS.index(op)
            s = f()
            u(self.atom(p['l'], env), ('local', s), op)
            if i in (1, 5):
                u(self.atom(p['v'], env), s, op)
            if i in (3, 4):
                arg, res = _fn_sig(p['fn'], f)
                u(arg, s, f"{op} arg")
                raises = p['fn'] in (3, 14)
                if i == 4:
                    out = f()
                    if not raises:
                        u(res, ('pair', s, out), f"{op} result")
                    return out
                if not raises:
                    u(res, s, f"{op} result")
            if i in (1, 2, 3):
                return ('unit',)
            return s
        # ---- format v2 (Phase 7, track M): MapRef. A map ref of values of type A has type
        # ('mapref', A); keys are nats. A plain op sees `Option[A]` = ('either', unit, A); with `d`
        # (`withDefaultValue`, ops 0..11) and for the `OptionOps` 13..16 the value type is A.
        if op == 'mrNew':
            k = p.get('k')
            if isinstance(k, bool) or k not in range(9):
                raise TypeErr(f"mrNew k {k!r}")
            a = f()
            want = ['k'] + (['n'] if k in (7, 8) else []) + (['init'] if k in (5, 6) else [])
            if sorted(p) != sorted(want + ['op']):
                raise TypeErr(f"mrNew {k}: fields {sorted(p)}")
            if k in (7, 8):
                n = p['n']
                if isinstance(n, bool) or not isinstance(n, int) or not 0 <= n <= MAX_NAT:
                    raise TypeErr(f"mrNew n {n!r}")
            if k in (5, 6):
                init = p['init']
                if not isinstance(init, list) or len(init) > 4:
                    raise TypeErr("mrNew init: at most 4 entries")
                ks = [e.get('k') for e in init]
                if len(set(ks)) != len(ks) or any(isinstance(x, bool) or not isinstance(x, int) or x < 0 for x in ks):
                    raise TypeErr("mrNew init: distinct nat keys")
                for e in init:
                    u(self.atom(e['v'], env), a, "mrNew init")
            return ('mapref', a)
        if op == 'mrSetter':
            t = f()
            u(self.atom(p['s'], env), ('setter', t), op)
            u(self.atom(p['v'], env), t, op)
            return ('bool',)
        if op in MR_OPS:
            i = MR_OPS.index(op)
            if 'd' in p and i > 11:
                raise TypeErr(f"{op}: d only for ops 0..11")
            a = f()
            u(self.atom(p['m'], env), ('mapref', a), op)
            u(self.atom(p['k'], env), ('nat',), f"{op} key")
            if 'd' in p:
                u(self.atom(p['d'], env), a, f"{op} default")
            plain = 'd' in p or i >= 13
            o = a if plain else ('either', ('unit',), a)
            if op == 'mrAccess':
                return self.prog(p['e'], {**env, p['x']: ('val', o), p['s']: ('val', ('setter', o))})
            if i in MR_ARG_OPS:
                u(self.atom(p['v'], env), o, f"{op} value")
            if i in (1, 3, 12, 13, 15):
                ret = ('unit',)
            elif i == 5:
                ret = ('bool',)
            elif i == 14:
                ret = ('either', ('unit',), a)
            else:
                ret = o
            if i in MR_FN_OPS:
                arg, res = _fn_sig(p['fn'], f)
                u(arg, o, f"{op} arg")
                if i in (4, 6, 10, 11, 16):
                    b = f()
                    if p['fn'] not in (3, 14):  # 3, 14 raise before they return
                        u(res, ('pair', o, b), f"{op} result")
                    ret = ('either', ('unit',), b) if i in (6, 11, 16) else b
                elif p['fn'] not in (3, 14):
                    u(res, o, f"{op} result")
            return ret
        # ---- format v2 (Phase 7, track H): NonEmptyHotswap (`hs0`: R = A; `hs1`: R = Option[A],
        # `NonEmptyHotswap.empty`) and Hotswap (`hs2`)
        if op == 'hsUse':
            kind = p.get('kind')
            if isinstance(kind, bool) or kind not in (0, 1, 2, 3):
                raise TypeErr(f"hsUse kind {kind!r}")
            a = self.res(p['res'], env) if kind in (0, 3) else self.fresh()
            xt = {0: ('hs0', a), 1: ('hs1', a), 2: ('hs2', a), 3: ('pair', ('hs2', a), a)}[kind]
            return self.prog(p['k'], {**env, p['x']: ('val', xt)})
        if op in ('hsSwap', 'hsGet', 'hsClear'):
            t = self.resolve(self.atom(p['h'], env))
            if t[0] not in ('hs0', 'hs1', 'hs2'):
                raise TypeErr(f"{op}: not a hotswap: {self.zonk(t)}")
            a = t[1]
            if op == 'hsSwap':
                u(self.res(p['res'], env), a, op)
                return a if t[0] == 'hs2' else ('unit',)
            if op == 'hsGet':
                yt = a if t[0] == 'hs0' else ('either', ('unit',), a)
                return self.prog(p['e'], {**env, p['y']: ('val', yt)})
            if t[0] == 'hs0':
                raise TypeErr("hsClear on a NonEmptyHotswap that is not of an Option")
            return ('unit',)
        # ---- format v2 (Phase 7, track D): `Dequeue` ('dq', A), `PQueue` ('pq', nat: the `Order` of
        # the runner compares numbers only). A list argument is a literal chain of pairs that ends
        # in unit, or a list result ('list', A); a list result is ('list', A).
        if op in ('dqNew', 'pqNew'):
            cap, unb = p.get('cap'), p.get('unb')
            if not isinstance(cap, int) or isinstance(cap, bool) or not 0 <= cap <= 2**31 - 1 or unb not in (0, 1):
                raise TypeErr(f"{op} {cap!r} {unb!r}")
            return ('dq', f()) if op == 'dqNew' else ('pq', ('nat',))
        if op in DQ_OPS or op in PQ_OPS:
            a = f()
            u(self.atom(p['q'], env), ('dq' if op in DQ_OPS else 'pq', a), op)
            if op in DP_COUNT:
                n = p.get('n')
                if not isinstance(n, int) or isinstance(n, bool) or not 0 <= n <= 2**31 - 1:
                    raise TypeErr(f"{op} n {n!r}")
                return ('list', a)
            if op.endswith('N'):
                t = self.resolve(self.atom(p['v'], env))
                if t[0] == 'list':
                    u(t[1], a, op)
                else:
                    while t[0] == 'pair':
                        u(t[1], a, op)
                        t = self.resolve(t[2])
                    if t != ('unit',):
                        raise TypeErr(f"{op}: not a list: {self.zonk(t)}")
                return ('list', a)
            if 'Offer' in op:
                u(self.atom(p['v'], env), a, op)
                return ('bool',) if 'TryOffer' in op else ('unit',)
            if op in ('dqReverse',):
                return ('unit',)
            if op in ('dqSize', 'pqSize'):
                return ('nat',)
            if 'TryTake' in op:
                return ('either', ('unit',), a)
            return a
        if op == 'syncStep':
            raise TypeErr("syncStep below the root")
        if op in RES_OPS:
            raise TypeErr(f"resource op {op!r} at a program position")
        raise TypeErr(f"unknown op {op!r}")

    def res(self, r, env):
        """The value type A of a resource node (`Resource[IO, A]`)."""
        op = r.get('op')
        if op == 'rPure':
            return self.atom(r['v'], env)
        if op == 'rEval':
            return self.prog(r['e'], env)
        if op == 'rMake':
            a = self.prog(r['acq'], env)
            self.prog(r['rel'], {**env, r['x']: ('val', a)})
            return a
        if op == 'rFlatMap':
            a = self.res(r['res'], env)
            k = r['k']
            if k.get('op') == 'rThrow':  # Phase 8, track N5: only as the k of an rFlatMap
                c = k.get('code')
                if not isinstance(c, int) or isinstance(c, bool) or not 0 <= c <= MAX_NAT:
                    raise TypeErr(f"rThrow: code {c!r}")
                return self.fresh()
            return self.res(k, {**env, r['x']: ('val', a)})
        if op == 'rBoth':
            return ('pair', self.res(r['a'], env), self.res(r['b'], env))
        if op == 'rGuaranteeCase':  # Phase 8, track N6: `fin` branches may be an `rThrow`
            a = self.res(r['res'], env)
            for b in ('succ', 'other'):
                k = r[b]
                if k.get('op') == 'rThrow':
                    c = k.get('code')
                    if not isinstance(c, int) or isinstance(c, bool) or not 0 <= c <= MAX_NAT:
                        raise TypeErr(f"rThrow: code {c!r}")
                else:
                    self.res(k, env)
            return a
        raise TypeErr(f"op {op!r} at a resource position")


RES_OPS = ('rPure', 'rEval', 'rMake', 'rFlatMap', 'rBoth', 'rThrow', 'rGuaranteeCase')
MAX_LIMIT = 2**31 - 1


def _ms(p):
    ms = p.get('ms')
    if not isinstance(ms, int) or isinstance(ms, bool) or not 0 <= ms <= MAX_NAT:
        raise TypeErr(f"ms {ms!r}")


def check_prog(p):
    """Return the (zonked) type of a closed program, or raise TypeErr. `syncStep` is allowed
    only at the root."""
    c = Checker()
    try:
        if p.get('op') == 'syncStep':
            lim = p['limit']
            if not isinstance(lim, int) or isinstance(lim, bool) or not 0 <= lim <= MAX_LIMIT:
                raise TypeErr(f"syncStep limit {lim!r}")
            return c.zonk(c.prog(p['e'], {}))
        return c.zonk(c.prog(p, {}))
    except (KeyError, TypeError, AttributeError) as e:
        raise TypeErr(f"malformed program: {e!r}") from e


def well_typed(p):
    try:
        check_prog(p)
        return True
    except TypeErr:
        return False
