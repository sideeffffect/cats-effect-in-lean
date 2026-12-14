"""Fixed cases for the format v2 ops of Phase 7 track M: `std.MapRef`.

Ops: `mrNew` (9 factories), `mrGet`, `mrSet`, `mrGetAndSet`, `mrUpdate`, `mrModify`, `mrTryUpdate`,
`mrTryModify`, `mrAccess`, `mrGetAndUpdate`, `mrUpdateAndGet`, `mrModifyState`, `mrTryModifyState`,
`mrUnsetKey`, `mrSetKeyValue`, `mrGetAndSetKeyValue`, `mrUpdateKeyValueIfSet`,
`mrModifyKeyValueIfSet`, `mrSetter` (wiki/methodology/difftest-program-format.md). The cases cover
`MapRef.scala` at v3.7.1, every factory: every operation alone (plain and `withDefaultValue`); a
user function that raises; `access` with a write to the same key and to another key before the
setter (the setter result differs between factories: `ConcurrentHashMap` vs the lens over one
immutable map); a setter called twice; a shard count 0 (`IllegalArgumentException`); an initial
map; two fibers that update the same key under small `runtime` thresholds; an external cancel
of an updating fiber.

Usage: python3 difftest/cases/gen_mapref.py   (writes mapref.jsonl; then
difftest/run.sh difftest/cases/mapref.jsonl > difftest/cases/mapref.expected.jsonl)
"""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
UNIT = {"t": "unit"}
NONE = {"t": "left", "v": UNIT}


def N(n): return {"t": "nat", "v": n}
def S(n): return {"t": "right", "v": N(n)}   # Some(n)
def V(x): return {"t": "var", "x": x}
def op(o, **k): d = {"op": o}; d.update(k); return d
def seq(*ps): return op("seq", ps=list(ps))
def bind(x, e, k): return op("bind", x=x, e=e, k=k)
def tr(e): return op("map", e=e, fn=1)          # result into the trace (`call fn 1`)
def start(e): return op("start", e=e)
def cede(n=1): return [op("cede") for _ in range(n)]


def new(k, n=2, init=None):
    p = op("mrNew", k=k)
    if k in (7, 8):
        p["n"] = n
    if k in (5, 6):
        p["init"] = [{"k": a, "v": N(b)} for a, b in (init or [])]
    return p


def mr(o, k, d=None, **kw):
    p = op(o, m=V("m"), k=N(k), **kw)
    if d is not None:
        p["d"] = N(d)
    return p


def acc(k, *body, d=None):
    p = op("mrAccess", m=V("m"), k=N(k), x="x", s="s", e=seq(op("delay", fn=1, arg=V("x")), *body))
    if d is not None:
        p["d"] = N(d)
    return p


def setter(v): return tr(op("mrSetter", s=V("s"), v=v))
def reads(): return [tr(mr("mrGet", k)) for k in range(4)]


def case(cid, prog, choices=None, runtime=None):
    c = {"v": 2, "id": cid, "mode": "replay"}
    if choices:
        c["choices"] = choices
    if runtime:
        c["runtime"] = runtime
    c["prog"] = prog
    return c


def all_ops():
    return [tr(mr("mrGet", 1)), tr(mr("mrSet", 0, v=S(3))), tr(mr("mrGetAndSet", 0, v=S(4))),
            tr(mr("mrUpdate", 0, fn=10)), tr(mr("mrModify", 0, fn=12)), tr(mr("mrTryUpdate", 2, fn=10)),
            tr(mr("mrTryModify", 2, fn=13)), tr(mr("mrGetAndUpdate", 3, fn=10)),
            tr(mr("mrUpdateAndGet", 3, fn=10)), tr(mr("mrModifyState", 3, fn=4)),
            tr(mr("mrTryModifyState", 3, fn=12)), tr(mr("mrUnsetKey", 3)), tr(mr("mrSetKeyValue", 3, v=N(8))),
            tr(mr("mrGetAndSetKeyValue", 3, v=N(9))), tr(mr("mrUpdateKeyValueIfSet", 3, fn=2)),
            tr(mr("mrModifyKeyValueIfSet", 3, fn=5)), tr(mr("mrUpdateKeyValueIfSet", 1, fn=2)),
            tr(mr("mrModifyKeyValueIfSet", 1, fn=5)), tr(mr("mrSet", 0, v=NONE)),
            acc(1, setter(S(6))), *reads()]


def dflt_ops():
    return [tr(mr("mrGet", 1, d=0)), tr(mr("mrSet", 1, d=0, v=N(4))), tr(mr("mrGetAndSet", 1, d=0, v=N(0))),
            tr(mr("mrUpdate", 2, d=0, fn=2)), tr(mr("mrModify", 2, d=0, fn=5)),
            tr(mr("mrTryUpdate", 2, d=3, fn=2)), tr(mr("mrTryModify", 2, d=3, fn=5)),
            tr(mr("mrGetAndUpdate", 0, d=1, fn=2)), tr(mr("mrUpdateAndGet", 0, d=1, fn=0)),
            tr(mr("mrModifyState", 0, d=1, fn=4)), tr(mr("mrTryModifyState", 0, d=1, fn=5)),
            acc(3, setter(N(0)), d=0), acc(3, setter(N(7)), d=0), *reads()]


cases = []
for k in range(9):
    cases.append(case(f"mr-all-{k}", bind("m", new(k, init=[(1, 2)]), seq(*all_ops()))))
    cases.append(case(f"mr-dflt-{k}", bind("m", new(k), seq(*dflt_ops()))))
    # user function that raises (pure function, inside `modify`/`update`/`tryModify`)
    cases.append(case(f"mr-raise-{k}", bind("m", new(k), seq(
        tr(mr("mrSet", 1, v=S(4))),
        op("attempt", e=tr(mr("mrUpdate", 1, fn=14))), op("attempt", e=tr(mr("mrModify", 0, fn=14))),
        op("attempt", e=tr(mr("mrTryModify", 1, fn=14))), op("attempt", e=tr(mr("mrModify", 2, d=0, fn=3))),
        op("attempt", e=tr(mr("mrModifyKeyValueIfSet", 1, fn=3))), *reads()))))
    # `access`, then a write to the same key, then the setter (false everywhere)
    cases.append(case(f"mr-access-same-{k}", bind("m", new(k), seq(
        tr(mr("mrSet", 0, v=S(1))), acc(0, tr(mr("mrSet", 0, v=S(2))), setter(S(3))), *reads()))))
    # `access`, then a write to another key, then the setter (the twins disagree)
    cases.append(case(f"mr-access-other-{k}", bind("m", new(k), seq(
        acc(0, tr(mr("mrSetKeyValue", 1, v=N(1))), setter(S(42))), *reads()))))
    # `access` on another key's write with an equal value (`set` of the old value)
    cases.append(case(f"mr-access-sameval-{k}", bind("m", new(k), seq(
        tr(mr("mrSet", 0, v=S(5))), acc(0, tr(mr("mrSet", 0, v=S(5))), setter(S(6))), *reads()))))
    # the setter runs twice (second call false)
    cases.append(case(f"mr-setter-twice-{k}", bind("m", new(k), seq(
        acc(2, setter(S(1)), setter(S(2))), acc(2, setter(NONE), setter(S(9))), *reads()))))
    # two fibers update the same key; small thresholds interleave the CAS loops
    q = bind("m", new(k), bind("f", start(seq(*[tr(mr("mrUpdate", 0, fn=10)) for _ in range(3)])), bind(
        "g", start(seq(tr(mr("mrModify", 0, fn=12)), tr(mr("mrTryUpdate", 0, fn=10)), tr(mr("mrUpdate", 1, fn=10)))),
        seq(tr(mr("mrUpdateAndGet", 0, fn=10)), op("join", f=V("f")), op("join", f=V("g")), *reads()))))
    for a in (2, 3):
        cases.append(case(f"mr-preempt-{k}-{a}", q, runtime={"cancelationCheckThreshold": 1, "autoYieldThreshold": a}))
    # external cancel of an updating fiber (handle 2)
    p = bind("m", new(k), bind("f", start(seq(*[tr(mr("mrUpdate", 0, fn=10)) for _ in range(4)])), seq(
        *cede(3), op("attempt", e=op("join", f=V("f"))), *reads())))
    for st in (1, 3):
        cases.append(case(f"mr-extcancel-{k}-{st}", p, choices=[0] * st + [{"cancel": 2}]))
# shard counts: 0 (IllegalArgumentException), 1, 3
for k in (7, 8):
    for n in (0, 1, 3):
        cases.append(case(f"mr-shards-{k}-{n}", bind("m", new(k, n=n), seq(
            tr(mr("mrSet", 0, v=S(1))), tr(mr("mrSet", 3, v=S(2))), acc(0, tr(mr("mrUnsetKey", 3)), setter(S(7))),
            *reads()))))
# initial maps
for k in (5, 6):
    for init in ([], [(0, 1), (1, 2), (2, 3), (3, 4)]):
        cases.append(case(f"mr-init-{k}-{len(init)}", bind("m", new(k, init=init), seq(
            tr(mr("mrUnsetKey", 0)), tr(mr("mrUpdate", 1, fn=11)), *reads(), tr(mr("mrUnsetKey", 2)),
            tr(mr("mrUnsetKey", 3)), acc(0, setter(S(5))), *reads()))))

with open(HERE / "mapref.jsonl", "w") as f:
    for c in cases:
        f.write(json.dumps(c) + "\n")
print(len(cases), "cases")
