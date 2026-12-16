# Difftest program format (v0 and v1) and Scala runner

> Sources: own design and implementation in `difftest/` (Phase 3 steps 1–2) and `tools/Difftest/` (Lean side), run 2026-11-10 against cats-effect 3.7.1; IO.scala, IOFiber.scala, IORuntime.scala, TestControl.scala at v3.7.1; first `cediff` replay runs (2026-11-10); format v1 (decision 30): `IO.scala:818-860`, `:1161-1162`, `:2173-2178`, `:2340-2402`, `Resource.scala:388-389`, `:464-531`, `:826-993`, `Queue.scala:105-106`, `:160-167`, `:871-988` at v3.7.1, own runs 2026-11-10
> Raw: [Difftest v1 notes](../../raw/project-decisions/2026-11-10-difftest-v1-notes.md); [First difftest agreement notes](../../raw/project-decisions/2026-11-10-first-difftest-agreement-notes.md); [Difftest runner notes](../../raw/project-decisions/2026-11-10-difftest-runner-notes.md); [Lean decoder notes](../../raw/project-decisions/2026-11-10-lean-difftest-decoder-notes.md); [Phase 0 decisions](../../raw/project-decisions/2026-11-10-phase0-decisions.md); [Difftest depth notes (track D)](../../raw/project-decisions/2026-11-10-difftest-depth-track-d-notes.md)

## Overview

This is the shared test-program language for the difftest. Scala and Lean read the same JSON.
The Scala runner is in `difftest/`. The Lean decoder, translation and replay run are in `tools/Difftest/` (section "Lean side").
Each AST node maps to **one fixed IO term** (table below). The Lean model must mirror these terms, not only their meaning, because replay compares task-level schedules.
Format version: `"v":1` (section "Format v1"). Both runners still accept `"v":0` lines; a v1 op in a v0 line is a decode error. The output line has the `v` of the input line. Any change to a node, a user function or an event is a new version.

## Values

JSON objects with a tag `t`.

| Value | JSON |
|-------|------|
| unit | `{"t":"unit"}` |
| bool | `{"t":"bool","v":true}` |
| nat | `{"t":"nat","v":3}` (0 ≤ n ≤ 9·10^15) |
| pair | `{"t":"pair","a":V,"b":V}` |
| either | `{"t":"left","v":V}`, `{"t":"right","v":V}` |
| outcome | `{"t":"succeeded","v":V}`, `{"t":"errored","code":n}`, `{"t":"canceled"}` |
| handles (output only) | `{"t":"fiber","id":n}`, `{"t":"ref","id":n}`, `{"t":"deferred","id":n}`, `{"t":"queue","id":n}` (v1) |

- Errors are `UserError(code)` with a nat code. An error that is not a `UserError` (harness or CE internal) prints as `{"t":"errored","exn":"Class: message"}`. A generated program must never produce it.
- Handles are made only at run time. The decoder rejects handle literals in the input.
- Handle ids count from 0 in creation order, per kind. Fiber handle 0 is the root fiber (replay mode). `start` and `racePair` (the losing fiber) give new fiber handles.

## Atoms and binding

- An **atom** (argument position) is a value literal or a variable `{"t":"var","x":"name"}`.
- Binding is by name with lexical scope and shadowing: `bind`, `handleErrorWith`, `guaranteeCase`, `case`, `split` bind value variables; `uncancelable` binds a poll name.
- The decoder checks scope: unbound variable, a poll used as a value, or `poll` with a name that is not a bound poll is a decode error.
- A poll can escape its `uncancelable` through a `start` in the body (the "escaped poll" case). This is allowed.

## Programs

Each program is `{"op":...}`. Interpretation is Scala at v3.7.1. `I(p)` is the interpretation of `p`, `⟦a⟧` is the value of atom `a`. `emit(e)` appends event `e` to the trace (a plain side effect inside the given `delay`).

| op | fields | IO term |
|----|--------|---------|
| `pure` | `v`: atom | `IO.pure(⟦v⟧)` |
| `raise` | `code`: nat | `IO.raiseError(UserError(code))` |
| `delay` | `fn`: nat, `arg`?: atom (default unit) | `IO.delay(call(fn, ⟦arg⟧))` |
| `bind` | `x`, `e`, `k` | `I(e).flatMap(x => I(k))` |
| `seq` | `ps`: non-empty list | `I(p1).flatMap(_ => I(p2)).flatMap(_ => …)` (left-nested) |
| `map` | `e`, `fn` | `I(e).map(v => call(fn, v))` |
| `handleErrorWith` | `e`, `x`, `k` | `I(e).handleErrorWith { case UserError(c) => I(k)[x := nat c]; case t => IO.raiseError(t) }` |
| `attempt` | `e` | `I(e).attempt.map(Right(v) ↦ right v; Left(UserError c) ↦ left (nat c); other ↦ throw)` |
| `uncancelable` | `poll`: name, `body` | `IO.uncancelable(poll => I(body))` |
| `poll` | `poll`: name, `e` | `poll(I(e))` |
| `onCancel` | `e`, `fin`, `tag`? (default 0) | `I(e).onCancel(IO.delay(emit fin) *> I(fin).void)` |
| `guaranteeCase` | `e`, `x`, `fin`, `tag`? | `I(e).guaranteeCase(oc => ocVal(oc).flatMap(o => IO.delay(emit fin+oc) *> I(fin)[x := o]).void)` |
| `canceled` | – | `IO.canceled.as(unit)` |
| `cede` | – | `IO.cede.as(unit)` |
| `never` | – | `IO.never` |
| `start` | `e` | `I(e).start.map(f => fiber(handle f))` |
| `join` | `f`: atom | `fib.join.flatMap(ocVal)` |
| `cancel` | `f`: atom | `fib.cancel.as(unit)` |
| `racePair` | `a`, `b` | `IO.racePair(I(a), I(b)).flatMap(Left(oc, fb) ↦ ocVal(oc).map(o => left(pair(o, fiber fb))); Right(fa, oc) ↦ … right(pair(fiber fa, o)))` |
| `sleep` | `ms`: nat | `IO.sleep(ms.millis).as(unit)` |
| `refNew` | `v` | `IO.ref(⟦v⟧).map(r => ref(handle r))` |
| `refGet` | `r` | `ref.get` |
| `refSet` | `r`, `v` | `ref.set(⟦v⟧) *> IO.delay { emit set; unit }` |
| `refModify` | `r`, `fn` | `ref.modify(s => call(fn, s) must be pair(next, out) ↦ (next, out))` |
| `deferredNew` | – | `IO.deferred[Val].map(d => deferred(handle d))` |
| `deferredGet` | `d` | `d.get` |
| `deferredComplete` | `d`, `v` | `d.complete(⟦v⟧).flatMap(ok => IO.delay { emit complete; bool ok })` |
| `async` | `cbs`: list, `fin`?, `tag`? | see below |
| `case` | `on`, `l`, `lk`, `r`, `rk` | either on `⟦on⟧`: left v ↦ `I(lk)[l := v]`, right v ↦ `I(rk)[r := v]` |
| `split` | `on`, `a`, `b`, `k` | pair on `⟦on⟧` ↦ `I(k)[a := fst, b := snd]` |

- `ocVal(oc)`: `Succeeded(fa)` ↦ `fa.map(succeeded)`; `Errored(t)` ↦ `IO.pure(errored code)`; `Canceled` ↦ `IO.pure(canceled)`.
- `async`: `IO.executionContext.flatMap(ec => IO.async(cb => IO.delay { id = next async id; emit asyncReg; for each callback i: sync ↦ fire now, later ↦ ec.execute(task "cb<id>.<i>" that fires); fin.map(f => IO.delay(emit fin) *> I(f).void) }))`. A callback entry is `{"when":"sync"|"later","ok":V}` or `{"when":…,"err":code}`. "Fire" means `emit cb` then `cb(Right v)` or `cb(Left UserError(code))`. So a test can call the callback 0, 1 or 2+ times, inside the registration or as a separate schedulable task, with or without a finalizer.
- A wrong value shape (for example `inc` on a pair, `join` on a ref) throws `TypeError`. It is not a `UserError`, so `handleErrorWith` and `attempt` rethrow it. Generators must make well-typed programs.

## Format v1

Decision 30: the `syncStep`/`SyncIO`, `Resource` and `Queue` mirrors need difftest support. New ops (`I_R(r)` is the `Resource[IO, Val]` of resource node `r`):

| op | fields | term |
|----|--------|------|
| `syncStep` | `e`, `limit` (≤ `Int.MaxValue`) | **root only.** Before the runtime starts, on the caller thread: `I(e).syncStep(limit).unsafeRunSync()`; then `Left(io) ↦ io`, `Right(a) ↦ IO.pure(a)`, a throw `t ↦ IO.raiseError(t)` (`AsyncLaws.scala:84-88`). The selected `IO` is the root fiber. |
| `timeout` | `e`, `ms` | `I(e).timeout(ms.millis)` (`IO.scala:818-823`, `850-860`) |
| `timeoutTo` | `e`, `ms`, `fb` | `I(e).timeoutTo(ms.millis, I(fb))` |
| `queueNew` | – | `Queue.unbounded[IO, Val].map(q => queue(handle q))` (`UnboundedAsyncQueue`, `Queue.scala:160-167`) |
| `queueOffer` | `q`, `v` | `q.offer(⟦v⟧).as(unit)` |
| `queueTake` | `q` | `q.take` |
| `queueTryTake` | `q` | `q.tryTake.map(Some(v) ↦ right v; None ↦ left unit)` |
| `allocatedCase` | `res` | `I_R(res).allocatedCase.map(_._1)` (`Resource.scala:464-531`) |
| `rPure` | `v` | `Resource.pure(⟦v⟧)` (resource position only) |
| `rEval` | `e` | `Resource.eval(I(e))` |
| `rMake` | `acq`, `x`, `rel` | `Resource.make(I(acq))(a => I(rel)[x := a].void)` |
| `rFlatMap` | `res`, `x`, `k` | `I_R(res).flatMap(v => I_R(k)[x := v])` |

- Resource positions: `allocatedCase.res`, `rFlatMap.res`, `rFlatMap.k`. A resource op elsewhere, or an `IO` op there, is a decode error. `syncStep` below the root is a decode error.
- `TimeoutException` is error code 999998 in the value language: `handleErrorWith` binds `nat 999998`, `attempt` gives `left (nat 999998)`, an outcome prints `{"t":"errored","code":999998}`, and `reportFailure` prints `TimeoutException` (no message). Lean: `Timeout.timeoutErr` (code 10^6). A program can catch a timeout (`nat 999998`) and raise it again as `UserError(999998)`; Scala then reports `UserError: UserError(999998)`. So Lean codes `UserError(c)` as `c + 2`, or `c + 3` when `c + 2 ≥ 10^6` (`userErr`, fixed 2026-11-10), and `userCode?` gives 999998 for both.
- `IdPoll`: a `poll` that `syncStep` gives to an `uncancelable` body is `IdPoll` (`IO.scala:2390-2394`): `poll(fa)` is `fa`. Lean: the poll value `poll 0 0` (`idPollVal`); `pollTerm` makes `poll(fa)` with mask id 0 the plain `fa`.
- Lean side: `timeout` is `Timeout.timeoutIO src ms`, where `src` codes `(node, snapshot, env)` and `Difftest.srcIO` builds `I(e)`; `timeoutTo` is `Timeout.timeoutToIO src c ms`, where `c` codes the fallback `I(fb)` (closure kind `timeoutFb`; `timeout` passes the descriptor `Val.none`, the `TimeoutException` fallback); the queue ops are the `Std.Queue` terms (`newIO`, `offerIO`, `takeIO`, `tryTakeIO`) plus the interpreter's `Map`; `allocatedCase` is `Resource.allocatedCase R res` plus `Map(_, _._1)`; the closures of the three mirrors run through `Env.dispatch` (`Std.Queue.call`, `Timeout.call`, `Resource.cloCall`). A queue is a model `Ref` cell (its buffer); the replay glue renumbers `Ref` and queue handles (`refH`, `queueH` internal events). A root `syncStep` runs `SyncStep.steppedRest` before the scheduler starts.
- `timeoutTo` with a user fallback runs on the model since 2026-11-10 (track D of batch 6.1; before, it was `unsupported`). Mutation check: a model that ignores the user fallback gives 41 mismatches in 5,000 cases.
- Resource restriction (Lean): `REnv.bind`, `REnv.acquire`, `REnv.release` take no heap view. So a program inside a resource node must not read state when Scala builds it (`join`, `cancel`, `deferredGet` at an eager position, `Prog.eagerReads`). Such a case is `unsupported` (`resource-reads-state`). The generator never makes one.
- Model bug `idpoll` (found and fixed 2026-11-10): the `Timeout` and `Resource` mirrors built `UnmaskRunLoop(fa, 0, 0)` for the `IdPoll` of `syncStep`, so the root fiber stayed masked after it. Fix: `IO.applyPoll`. Regression cases: `difftest/corpus/fixed-idpoll-*.json` (`expect: agree`). Details: [Difftest v1 notes](../../raw/project-decisions/2026-11-10-difftest-v1-notes.md), [idpoll notes](../../raw/project-decisions/2026-11-10-idpoll-fix-notes.md).

## Format v2 (Phase 6, decision 51)

New ops, each one `IO#` entry point. `"v":2`; a v2 op in a v0/v1 case is a decode error (pre-pass `checkNoV2` in `Json.scala` and `Prog.lean`).

| op | fields | term |
|----|--------|------|
| `race` | `a`, `b` | `I(a).race(I(b)).map { Left(v) ↦ left v; Right(v) ↦ right v }` |
| `raceOutcome` | `a`, `b` | `I(a).raceOutcome(I(b)).flatMap { Left(oc) ↦ ocVal(oc).map(left); Right(oc) ↦ ocVal(oc).map(right) }` |
| `both` | `a`, `b` | `I(a).both(I(b)).map { (x, y) ↦ pair(x, y) }` |
| `bothOutcome` | `a`, `b` | `I(a).bothOutcome(I(b)).flatMap { (oa, ob) ↦ ocVal(oa).flatMap(x => ocVal(ob).map(y => pair(x, y))) }` |

- Lean: `Model/Race.lean` terms; sources are `raceSrcA`/`raceSrcB` codes rebuilt by `Env.srcIO` with the snapshot. Generator: type-directed productions plus `tpl_comb` and `tpl_combCancel` (decision 50). Counts: `difftest/py/opcount.py` ([race and both model](../cats-effect/race-both-model.md)).

### Format v2 op of batch 6.3

| op | fields | term |
|----|--------|------|
| `parTraverseN` | `n` (1..1000), `xs`: list of atoms, `x`, `f` | `IO.parTraverseN(n)(⟦xs⟧)(a => I(f)[x := a]).map(list)`; the list result is right-nested pairs ending in unit |

- Lean: `Model/ParTraverse.lean` (`parTraverseNIO`); lambdas `ptF`, `ptList`. The generator (`tpl_parTraverse`, `tpl_parTraverseCancel`) uses at most 5 inputs. From 5 the supervision set is a `HashSet` whose order the mirror takes as an input (`ho`). For such a case `cediff` adds `alternatives`: the distinct replay results for every order of the children (`rankOrder perm all xs`: rank of element `x` is `perm[i]`, `i` its index in `all`, the ghost list of every element the `HashSet` held, in insertion order: one per child, whatever fiber ids the children got). The first version ranked fiber `t` by `perm[t % k]`, which assumed consecutive child fiber ids; track S's case `g61-9094` (children that start fibers) broke it. It is now the fixed case `pth-regress-g61-9094`. `drive.py` accepts the case if the Scala run equals one of them. Fixed cases: `difftest/hashcases/partraverse_hash.jsonl` (no golden file: the identity-hash order may change between JVM runs). In `pth-raise-parent-n5` the insertion order does not match Scala; exactly one of the 120 orders does. See [parTraverseN model](../cats-effect/partraverse-model.md).

### Format v2 ops of track G (same version, same `checkNoV2` gate)

| op | fields | term |
|----|--------|------|
| `guarantee` | `e`, `fin`, `tag`? | `I(e).guarantee(IO.delay(emit fin) *> I(fin).void)` |
| `bracket` | `acq`, `x`, `use`, `rel`, `tag`? | `I(acq).bracket(a => I(use)[x := a])(a => IO.delay(emit fin) *> I(rel)[x := a].void)` |
| `bracketCase` | `acq`, `x`, `use`, `y`, `rel`, `tag`? | `I(acq).bracketCase(a => I(use)[x := a])((a, oc) => ocVal(oc).flatMap(o => IO.delay(emit fin+oc) *> I(rel)[x := a, y := o].void))` |
| `bracketFull` | `poll`, `acq`, `x`, `use`, `y`, `rel`, `tag`? | `IO.bracketFull(p => I(acq)[poll := p])(…)(…)` (use and release as `bracketCase`) |

- Events: `{"ev":"fin","op":"guarantee"|"bracket","tag":n}`, `{"ev":"fin","op":"bracketCase"|"bracketFull","tag":n,"oc":O}`.
- `use` does not see `y` or the poll; `rel` sees `x` and `y`.
- Lean side: the ops run on the mirror `Model/Bracket.lean` (`Bracket.guaranteeIO`, `bracketIO`, `bracketCaseIO`, `bracketFullIO`); `Env.bracketSrcIO` rebuilds `I(e)`, `I(fin)` and `I(acq)` from the build-time snapshot; trace event `TraceEv.finV2`.
- `Prog.eagerReads`: `guarantee` builds `e` and `fin` at once; `bracket`/`bracketCase` build `acq`.
- Fixed cases `cases/bracket.jsonl` (`cases/gen_v2.py`). Generator: weights `guarantee`, `bracket*`, `tpl_bracket` (bracket in a child that the parent cancels).
- Failure text of `UserError(999998)`: track G first changed the Scala text; track D fixed it on the Lean side instead (`userErr 999998 ≠ timeoutErr`). After the merge only D's fix is kept (Scala `Runner.scala` unchanged).
- See [guarantee and bracket model](../cats-effect/bracket-model.md).

### Format v2 ops of track M (same version, same `checkNoV2` gate)

| op | fields | term |
|----|--------|------|
| `memoize` | `e` | `I(e).memoize.map(get => memo(handle get))` (`IO.scala:944-945`) |
| `memoGet` | `m`: atom | the `get` of memo handle `⟦m⟧` (the `IO[Val]` itself) |

- Value `{"t":"memo","id":n}` (output only; handles count `memoize` calls). A literal is a decode error.
- Lean side: `Memoize.memoizeIO src` (`Model/Memoize.lean`) plus the `Map` of the handle; `src` is a `memoSrc` code (snapshot, `Env.srcIO` rebuilds `I(e)`); the handle value is the `get` code (`Memoize.Eff.get`). `memoGet` translates the code back (`Memoize.getOfVal?`).
- The mirror makes model `Deferred` and `Ref` cells. So the glue renumbers `Deferred` handles too (internal event `deferredH`, emitted where Scala calls `h.newDeferred`), and memo handles (`memoH`).
- `Prog.eagerReads`: `memoize` builds `e` at once.
- Fixed cases `cases/memoize.jsonl` (`cases/gen_memo.py`). Generator: `tpl_memo` and `memoGet` (gen.py docstring). See [memoize model](../cats-effect/memoize-model.md).

### Format v2 ops of track Res (same version, same `checkNoV2` gate)
| op | fields | term |
|----|--------|------|
| `rUse` | `res`, `x`, `k` | `I_R(res).use(x => I(k))` |
| `rAllocated` | `res`, `x`, `k` | `I_R(res).allocated.flatMap { case (x, rel) => I(k).flatMap(b => rel.as(b)) }` |
| `rBoth` (resource position) | `a`, `b` | `I_R(a).both(I_R(b)).map { case (x, y) => pair(x, y) }` |
- Lean side: `Model/ResourceUse.lean` (`foldLoop`, `allocatedIO`, `bothRes`); `renvF` wraps each level with `UEnv.rx`; `uenvOf p`; resource codes `ruRes`, `rbA`, `rbB` (`UEnv.resOf`); `srcIO` and `bracketSrcIO` rebuild `USrc` codes with `ResourceUse.srcU`.
- `Prog.eagerReads`: `rUse`/`rAllocated` build `res` at once; `rBoth` builds both sides.
- Fixed cases `cases/resuse.jsonl` (`cases/gen_res.py`). Generator: `rUse`, `rAllocated`, `res_both`, `tpl_resBoth` (a `both` whose one release raises: CE-0020). See [Resource use, allocated, both](../cats-effect/resource-use-both-model.md).

### Format v2 ops of track Q (Phase 7; same version, same `checkNoV2` gate)
| op | fields | term |
|----|--------|------|
| `qNew` | `kind`, `cap` | `Queue.<kind>[IO, Val]` applied to `cap`, then `.map(q => VQueue(h.newQueue(q)))`; kinds `bounded`, `dropping`, `circularBuffer`, `synchronous`, `unbounded`, and the private `Concurrent` factories `boundedConc`, `unboundedConc`, `droppingConc` (`Queue.scala:93-110`); `cap` 0..2^31-1, at least 1 for `dropping`, `circularBuffer`, `boundedConc`, `droppingConc` |
| `qOffer` | `q`, `v` | `queueOf(q).offer(v).as(VUnit)` |
| `qTryOffer` | `q`, `v` | `queueOf(q).tryOffer(v).map(VBool(_))` |
| `qTake` | `q` | `queueOf(q).take` |
| `qTryTake` | `q` | `queueOf(q).tryTake.map { case Some(v) => VRight(v); case None => VLeft(VUnit) }` |
| `qSize` | `q` | `queueOf(q).size.map(n => VNat(n))` |
| `qTryTakeN` | `q`, `n` | `queueOf(q).tryTakeN(if (n == 0) None else Some(n)).map(listVal)` (review batch 20, C6) |
- Lean side: `Std/QueueFactory.lean` (`newIO`, `offerIO`, ...); a `qNew` queue is the object reference `Val.fn o`, printed as a queue handle through the `queueH o` event; lambdas `qHandle`, `qBool`, `qNat`. `typecheck.py` type `queue2` (the v1 ops take the v1 `queue`, whose Lean value is a buffer cell).
- Fixed cases `cases/queue2.jsonl` (`cases/gen_v2_queue.py`). Generator: `tpl_queue2`, appended with its own RNG (`p_queue2`). See [Queue families model](../cats-effect/queue-families-model.md).

### Format v2 ops of Phase 7 track S (same version, same `checkNoV2` gate)

| op | fields | term |
|----|--------|------|
| `semNew` | `n` (0..1000) | `Semaphore.apply(n)` with `F = IO`, then `.map(s => sem(handle s))` (`Semaphore.scala:130-133`) |
| `semAcquireN` | `s`, `n` | `semOf(⟦s⟧).acquireN(n).as(unit)` |
| `semReleaseN` | `s`, `n` | `semOf(⟦s⟧).releaseN(n).as(unit)` |
| `semTryAcquireN` | `s`, `n` | `semOf(⟦s⟧).tryAcquireN(n).map(bool)` |
| `semAvailable` | `s` | `semOf(⟦s⟧).available.map(nat)` |
| `semCount` | `s` | `semOf(⟦s⟧).count.map(c => if (c >= 0) right(nat c) else left(nat -c))` |
| `semPermit` | `s`, `e` | `semOf(⟦s⟧).permit.use(_ => I(e))` |
| `mutexNew` | – | `Mutex[IO].map(m => mutex(handle m))` (`Mutex.scala:68-74`) |
| `mutexLock` | `m`, `e` | `mutexOf(⟦m⟧).lock.use(_ => I(e))` |

- Values `{"t":"sem","id":n}`, `{"t":"mutex","id":n}` (output only; a literal is a decode error).
- Lean side: `Model/Semaphore.lean`, `Model/Mutex.lean`; a lock is a reference to its object closure (`SL.obj q`, `ML.obj q`), printed through the internal events `semH`/`mutexH` (emitted where Scala calls `h.newSem`/`h.newMutex`). Lambdas `semHandle`, `semUse`, `semVal`, `semCountMap`, `mutexHandle`, `mutexUse`; `Env.dispatchSem` runs the mirror closures (also from `Bracket`, for `permit.use`/`lock.use`).
- `I(e)` of `semPermit`/`mutexLock` is built when `use` calls the function (lazy, not `eagerReads`).
- Fixed cases `cases/semaphore.jsonl` (`cases/gen_semaphore.py`, 24 cases). Generator: `gen_case` appends a `tpl_sem` or `tpl_mutex` scenario with its own RNG (`p_sem`). See [Semaphore and Mutex model](../cats-effect/semaphore-mutex-model.md).

### Format v2 ops of track L (Phase 7; same version, same `checkNoV2` gate)

| op | fields | term |
|----|--------|------|
| `cdlNew` | `n` (1..1000) | `CountDownLatch.apply` (`F = IO`, count `n`), then `.map(l => latch(handle l))` |
| `cdlRelease` | `l`: atom | `latchOf(⟦l⟧).release.as(VUnit)` |
| `cdlAwait` | `l`: atom | `latchOf(⟦l⟧).await.as(VUnit)` |
| `cbNew` | `n` (1..1000) | `CyclicBarrier.apply` (`F = IO`, capacity `n`), then `.map(b => barrier(handle b))` |
| `cbAwait` | `b`: atom | `barrierOf(⟦b⟧).await.as(VUnit)` |

- Values `{"t":"latch","id":n}`, `{"t":"barrier","id":n}` (output only; generated cases never print them). A literal is a decode error. `n < 1` is a decode error (Scala `apply` throws while it builds the term).
- Lean side: `Std/CountDownLatch.lean`, `Std/CyclicBarrier.lean` (`apply?`, `releaseIO`, `awaitIO`); the model value is the object closure reference (`latchOf?`, `barrierOf?`); lambdas `latchHandle`, `barrierHandle`. In the Lean decoder these ops are parsed before the big `match` (as `parTraverseN`).
- Fixed cases `cases/latch.jsonl` (`cases/gen_latch.py`). Generator: `tpl_latch`, `tpl_barrier_race`, appended by `gen_case` with their own RNG (`p_latch`). See [CountDownLatch and CyclicBarrier model](../cats-effect/latch-barrier-model.md).

### Format v2 ops of track V (Phase 7; same version, same `checkNoV2` gate)

| op | fields | term |
|----|--------|------|
| `supUse` | `aw`, `rs`, `cv` (booleans), `x`, `k` | `SupervisorShim(aw, rs, cv).use(s => I(k)[x := sup(h.newSup(s))])`: `Supervisor.apply(aw, if rs then Some(_ => true) else None)` (`private[std]`; `IO` takes the `Async` state), or `applyForConcurrent` if `cv` |
| `supervise` | `s`: atom, `e` | `supOf(⟦s⟧).supervise(I(e)).map(f => fiber(h.fiberHandle(f)))` |

- Value `{"t":"sup","id":n}` (output only; generated cases never print it). A literal is a decode error.
- Lean side: `Std/Supervisor.lean` (`useIO`, `superviseIO`); lambdas `supUseK`, `supSrc` (snapshot, `Env.srcIO`), `supFiberHandle`, `alwaysTrue`; `Env.dispatchSup` (fuel), `Env.supOrder` (map order from the ghost insertion index). With `rs`, the fiber is the restart wrapper: `join`/`cancel` call its methods; its handle comes from the internal event `wrapH`; it has no task label (`fibers` omits it on both sides); an external cancel of its handle is skipped on both sides.
- `IllegalStateException: supervisor already shutdown` prints as an exception (`Prog.userCodeV?`, `drive.py` `LIB_EXNS`).
- Alternatives: if a map held ≥ 2 entries (ghost counter after the insertion-order replay), every order of up to 5 entries.
- Fixed cases `cases/supervisor.jsonl` (`cases/gen_supervisor.py`). Generator: `tpl_sup`, appended by `gen_case` with its own RNG (`p_sup`). See [Supervisor model](../cats-effect/supervisor-model.md).

### Format v2 ops of track P7D (Phase 7; same version, same `checkNoV2` gate)

| op | fields | term |
|----|--------|------|
| `dUse` | `par`, `aw` (booleans), `x`, `k` | `(if par Dispatcher.parallel(aw) else Dispatcher.sequential(aw)).use(d => I(k)[x := disp(h.newDisp(d))])` |
| `dSubmit` | `d`: atom, `e` | `{ val fa = I(e); IO(dispOf(⟦d⟧).unsafeToFutureCancelable(fa)).map(p => fut(h.newFut(p))) }` |
| `dForget` | `d`: atom, `e` | `{ val fa = I(e); IO(dispOf(⟦d⟧).unsafeRunAndForget(fa)).as(VUnit) }` |
| `dCancel` | `f`: atom | `IO(futOf(⟦f⟧)._2()).map(c => fut(h.newFut((c, null))))` |
| `dPoll` | `f`: atom | `IO(futOf(⟦f⟧)._1.value).map(pollVal)`: `None` → `left(unit)`; `Success(v)` → `right(right(v))`; `Failure(UserError(c))` → `right(left(nat c))`; another failure → `right(left(unit))` |

- `Cpus` = 1: `DispatcherShim.oneCpu` sets the `static final` field once (`sun.misc.Unsafe`), so the worker choice (`ThreadLocalRandom.nextInt(Cpus)`) is fixed; `dUse` raises a harness error otherwise. (Not a JVM flag: `-XX:ActiveProcessorCount=1` changes the JVM for every op and moved a track V map order.)
- Values `{"t":"disp","id":n}`, `{"t":"fut","id":n}` (output only). A literal is a decode error. `dCancel` of a cancel future is ill-typed (`typecheck.py`: `fut` vs `cfut`).
- Lean side: `Std/Dispatcher.lean` (`useIO'`, `submitIO`, `cancelIO`, `dispOf?`, `cancelOf?`); lambdas `dUseK`, `dSrc` (snapshot, `Env.srcIO`, `Env.bracketSrcIO`), `dFutHandle`, `dPollThunk`, `dPollVal`. The mirror's closures are dispatched in `Env.dispatch`, `Env.dispatchSup` and `Env.dispatchRes`; its descriptors in `Env.srcIO`/`bracketSrcIO`.
- `IllegalStateException: Dispatcher already closed` prints as an exception (`Prog.userCodeV?`, `Replay.errText`, `drive.py` `LIB_EXNS`).
- Alternatives: `dSubmit`, `dForget`, `dCancel` count as `supervise` for the map-order alternatives (`Env.dispCount`). The Scala JVM runs with `-XX:hashCode=2` (all identity hashes equal), so Scala's map order is the insertion order, one of the alternatives.
- Fixed cases `cases/track_p7d_dispatcher.jsonl` (`cases/gen_dispatcher.py`, 68; named to sort after `supervisor.jsonl`, see the generator doc). Generator: `tpl_disp`, appended by `gen_case` with its own RNG (`p_disp`). See [Dispatcher model](../cats-effect/dispatcher-model.md).

### Format v2 ops of track A (Phase 7; same version, same `checkNoV2` gate)

| op | fields | term |
|----|--------|------|
| `acOf` | `k` (0 or 1), `v`: atom | `k = 0`: `AtomicCell[IO].of(⟦v⟧)`; `k = 1`: `AtomicCell.concurrent` (type `Val`) of `⟦v⟧`; then `.map(c => cell(h.newCell(c)))` |
| `acEmpty` | none | `AtomicCell[IO].empty[Val](using valZero, IO.asyncForIO).map(...)`; `valZero.empty = nat 0` |
| `acGet` | `c`: atom | `cellOf(⟦c⟧).get` |
| `acSet`, `acGetAndSet` | `c`, `v`: atoms | `cellOf(⟦c⟧).set(⟦v⟧).as(VUnit)`, `cellOf(⟦c⟧).getAndSet(⟦v⟧)` |
| `acModify`, `acUpdate`, `acGetAndUpdate`, `acUpdateAndGet` | `c`: atom, `fn` | `cellOf(⟦c⟧).<op>(s => call(fn, s))`; `modify`: the result must be a pair (else `TypeError`); `update`: `.as(VUnit)` |
| `acEvalModify`, `acEvalUpdate`, `acEvalGetAndUpdate`, `acEvalUpdateAndGet` | `c`: atom, `x`, `e` | `cellOf(⟦c⟧).<op>(s => I(e)[x := s])`; `evalModify`: `.map` to a pair; `evalUpdate`: `.as(VUnit)` |

- `k = 1` reaches `ConcurrentImpl` through the `private[effect]` `AtomicCell.concurrent` (the `of` of a `Concurrent`-only `F`); `IO`'s own `of` is always `AsyncImpl`.
- Values `{"t":"cell","id":n}` (output only; generated programs never print a cell). A literal is a decode error. Type `('cell', A)` in `typecheck.py`.
- Lean side: `Prog.acOf`, `acEmpty`, `acGet`, `acVal i`, `acFn i`, `acEval i` (`i` = the mirror's operation index, `acOpName i` the JSON name); lambdas `acCellHandle`, `acPureFn` (no environment), `acEvalFn`, `acPairCheck`; mirror `Std/AtomicCell.lean` (`opIO`, `ofIO`, `emptyIO`). Its closures are dispatched in `Env.dispatch` (`libClo?`, `.acell`) and `Env.dispatchSemLeaf` (the `use` functions of `lock.surround`), both through `Env.dispatchAC`.
- Fixed cases `cases/atomiccell.jsonl` (`cases/gen_atomiccell.py`, 36). Generator: `tpl_ac`, appended by `gen_case` with its own RNG (`p_ac`). See [AtomicCell model](../cats-effect/atomiccell-model.md).

### Format v2 ops of track H (Phase 7; same version, same `checkNoV2` gate)

| op | fields | term |
|----|--------|------|
| `hsUse` | `kind` (0-3), `res` (kinds 0, 3), `x`, `k` | kind 0 `NonEmptyHotswap(I_R(res))`, 1 `NonEmptyHotswap.empty`, 2 `Hotswap.create`, 3 `Hotswap(I_R(res))` (all with `F = IO`, `R = Val`); then `.use(h => I(k)[x := hs(h.newHs(kind, h))])` (kind 3: `x := pair(hs, r)`) |
| `hsSwap` | `h`, `res` | kind 0: `swap(I_R(res)).as(VUnit)`; kind 1: `swap(I_R(res).map(Some(_))).as(VUnit)`; `Hotswap`: `swap(I_R(res))` (returns `R`) |
| `hsGet` | `h`, `y`, `e` | kind 0: `get.use(y => I(e))`; kind 1: `getOpt.use(o => I(e)[y := optVal(o)])`; `Hotswap`: `get.use(o => ...)`; `optVal`: `Some(v)` → `right(v)`, `None` → `left(unit)` |
| `hsClear` | `h` | `clear.as(VUnit)` (kinds 1, 2; kind 0 is ill-typed) |

- Value `{"t":"hs","id":n}` (output only; generated cases never print it). `typecheck.py` types `hs0`, `hs1`, `hs2` (with the resource type).
- The deprecated `Hotswap` is called through `std/HotswapShim.scala` (no deprecation warnings).
- Lean side: `Std/Hotswap.lean` (`useIO`, `swapIO`, `hswapIO`, `getUseIO`, `getOptUseIO`, `clearIO`); lambdas `hsUseK`, `hsRes` (resource code, `resOfR`), `hsGetK`; `Env.dispatchHs`; descriptors in `Env.srcIO`/`bracketSrcIO`; `Translate.rawEnv.bind` and `uenvOf` add `Hotswap.bindH`/`resOfH` (`next.map(_.some)`). Kind 1 binds `pair (nat 1) h` (static type information for `hsSwap`).
- Library exceptions (`IllegalStateException` with three messages, `NoSuchElementException: None.get`) print as exceptions (`Prog.userCodeV?`, `Replay.errText`, `drive.py` `LIB_EXNS`).
- `Prog.eagerReads`: `hsUse` and `hsSwap` build `I_R(res)` at once.
- Generator: `tpl_hs`, appended by `gen_case` with its own RNG (`p_hs`). See [Hotswap model](../cats-effect/hotswap-model.md).

### Format v2 ops of track M, batch 7.4 (Phase 7; same version, same `checkNoV2` gate)

`MapRef[IO, Int, Option[Val]]` (`std.MapRef`). Keys are nats. An `Option` value is `left(unit)` (`None`) or `right(v)` (`Some(v)`).

| op | fields | term |
|----|--------|------|
| `mrNew` | `k` (0-8); `n` (k 7, 8); `init` (k 5, 6: at most 4 entries `{"k":nat,"v":atom}`, distinct keys) | factory `k`: 0 `ofConcurrentHashMap`, 1 `inConcurrentHashMap[SyncIO, IO]`, 2 `MapRef[IO, ...]` (`apply`), 3 `ofScalaConcurrentTrieMap`, 4 `inScalaConcurrentTrieMap[SyncIO, IO]`, 5 `ofSingleImmutableMap(Map.from(init))`, 6 `inSingleImmutableMap[SyncIO, IO]` on the same map, 7 `ofShardedImmutableMap(n)`, 8 `inShardedImmutableMap[SyncIO, IO]` with `n`; then `.map(m => mapref(h.newMapRef(m)))` |
| `mrGet`, `mrSet`, `mrGetAndSet`, `mrUnsetKey`, `mrSetKeyValue`, `mrGetAndSetKeyValue` | `m`, `k`, `v` (set ops), optional `d` (ops 0-11) | `ref(⟦m⟧, ⟦k⟧, d).<op>(⟦v⟧)`; `d`: `withDefaultValue(⟦d⟧)` (plain values) |
| `mrUpdate`, `mrModify`, `mrTryUpdate`, `mrTryModify`, `mrGetAndUpdate`, `mrUpdateAndGet`, `mrModifyState`, `mrTryModifyState`, `mrUpdateKeyValueIfSet`, `mrModifyKeyValueIfSet` | `m`, `k`, `fn`, optional `d` (ops 0-11) | the op with `s => call(fn, s)`; `modifyState`: `State(s => call(fn, s))`; `modify` results must be pairs |
| `mrAccess` | `m`, `k`, optional `d`, `x`, `s`, `e` | `ref(⟦m⟧, ⟦k⟧, d).access.flatMap { case (o, set) => I(e)[x := o, s := setter(set)] }` |
| `mrSetter` | `s`, `v` | `IO.pure(⟦v⟧).flatMap(setterOf(⟦s⟧)).map(VBool(_))` |

- Every op ends with one `.map(conv)` on both sides (`Option` to `left`/`right`, `Boolean` to `bool`, unit results to `unit`).
- Values `{"t":"mapref","id":n}` and `{"t":"setter","id":n}` (output only; generated programs never print them). Literals are decode errors. Types `('mapref', A)` and `('setter', T)` in `typecheck.py`.
- User functions 10-14 work on `Option` values (table below).
- Lean side: `Prog.mrNew`, `mrVal i`, `mrFn i`, `mrAccess`, `mrSetter` (`i` = the mirror's operation index, `mrOpName i` the JSON name); lambdas `mrHandle`, `mrUserFn`, `mrOut`, `mrAccK`; mirror `Std/MapRef.lean` (`factoryIO`, `opIO`); `Env.dispatchMR`. Library exception `IllegalArgumentException: Shards count should be greater than zero` (`mrNew` k 7, 8 with `n = 0`): `Prog.mrIaeCode`, `Replay.errText`, `drive.py` `LIB_EXNS`.
- Fixed cases `cases/mapref.jsonl` (`cases/gen_mapref.py`, 109). Generator: `tpl_mr`, appended by `gen_case` with its own RNG (`p_mr`); keys 0-3 only (the mirror of the immutable `Map` object identity is exact for at most 4 keys in one map). See [MapRef model](../cats-effect/mapref-model.md).

### Format v2 ops of track N4, batch 8.9 (Phase 8; same version, same `checkNoV2` gate)

`IOLocal[Val]` (`cats.effect.IOLocal`).

| op | fields | term |
|----|--------|------|
| `localNew` | `v` | `IOLocal(⟦v⟧).map(l => local(h.newLocal(l)))` |
| `localGet`, `localReset`, `localGetAndReset` | `l` | `localOf(⟦l⟧).<op>` |
| `localSet`, `localGetAndSet` | `l`, `v` | `localOf(⟦l⟧).<op>(⟦v⟧)` |
| `localUpdate`, `localModify` | `l`, `fn` | `localOf(⟦l⟧).<op>(s => call(fn, s))`; `modify` results must be pairs |

- Unit results (`set`, `reset`, `update`) map to `unit`.
- Value `{"t":"local","id":n}` (output only); a literal is a decode error. Type `('local', A)` in `typecheck.py`.
- An exception of `fn` leaves the run loop (CE-0144). The Scala harness records it (`noteEscape`, also in `WorkerThread`-style task runs); the replay stops with outcome `{"t":"uncaught","code":n}` (or `"exn"`) after that step. Lean: `Summary.uncaught` (`Replay.summaryJson`).
- Lean side: `Prog.localNew`, `Prog.localOp i` (`i` = `IOLocal.opIO` index, `localOpNames`); lambdas `localHandle`, `localPureFn`; mirror `Model/IOLocal.lean`; `Env.dispatch` decodes `IOLocal.LL` ids first.
- Generator: `tpl_local`, appended by `gen_case` with its own RNG (`p_local`, name base 150000): parent ops, 0-2 started fibers (copied state), joins or cancels, a final `get`; `fn` 3 (raise) rarely. See [IOLocal model](../cats-effect/iolocal-model.md).

### Format v2 op of track N5, batch 8.10 (Phase 8; same version, same `checkNoV2` gate)

| op | fields | term |
|----|--------|------|
| `rThrow` | `code` | only as `rFlatMap.k`: `I_R(res).flatMap(_ => throw UserError(code))` (the `flatMap` function throws; it does not return a `Resource`) |

- `rThrow` anywhere else (root, `allocatedCase.res`, `rUse.res`, `rFlatMap.res`) is a decode error on both sides (Scala `Json.res(kPos)`, Lean `Pos.resK`).
- Lean side: `Prog.rThrow`; `Translate.trRes` raises `TrErr.userThrow e` (not a type error); `allocatedCase`/`rUse` build sites turn a user `.error e` into `TrErr.ofErr e`; `Env.ofTr` re-raises it as the user's exception, so the model's `Bind` function throws (CE-0145). A throw while the root itself is built is a translate error.
- Generator: `tpl_resThrow` (weight 1.0) appended by `gen_case` with its own RNG (`difftest-resthrow:{seed}:{i}`, `p_res_throw` 0.03, name base 160000): shapes: after `make`, after `map` (a `Pure` frame after the `Allocate`), nested, after any resource tree (a pure tree gets a `make` first); consumers `rUse`, `rAllocated`, `allocatedCase`, `rBoth`, half under `attempt`. `typecheck.py` accepts it only as `k`.

### Format v2 op of track N6, batch 8.11 (Phase 8; same version, same `checkNoV2` gate)

| op | fields | term |
|----|--------|------|
| `rGuaranteeCase` | `res`, `succ`, `other` (resources) | `I_R(res).guaranteeCase { case Outcome.Succeeded(_) => I_R(succ).map(_ => ()); case _ => I_R(other).map(_ => ()) }` (value type of `res`) |

- `succ` and `other` are built when `fin` is called, so an `rThrow` at their top makes `fin` throw (CE-0146). `rThrow` is allowed there and as `rFlatMap.k` only. `IO#guaranteeCase` calls `fin(Canceled)` when it builds its program (`IO.scala:525`), so a throwing `other` fails before the acquire.
- Lean side: `Prog.rGuaranteeCase`; `trRes` gives `ResourceGuarantee.gcRes` with the codes `rgRes` (`I_R(res)`, through `resOfR`) and `rgFin` (`REnv.bind`: picks the branch by `.ocSucceeded`, then `.flatMap(_, rgVoid)`; a `TrErr.userThrow` of the branch is a throw of `fin`). `rawEnv` = `rawEnvBase` with `ResourceGuarantee.gU` (the `Allocate` closures of the mirror); `Env.dispatch`/`dispatchRes` decode `GLam` ids (namespace 161), `srcIO`/`bracketSrcIO` the `GSrc` sources.
- Generator: `tpl_res_gc`, weight `tpl_resGc` **0 by default** (the default cases are byte-identical to before; `selftest.py` 60 s bound). `opcount.py --set tpl_resGc=3.4` turns it on (`p_res_gc` 0.3, own RNG `difftest-resgc:{seed}:{i}`, name base 161000). Shapes: `res` a completing `make` or any tree; each branch `rThrow`, `Resource.pure(())`, an `eval` (raise 40 %), or any tree; the node alone, after a `make`, or before a `make`/raise; consumers as `tpl_resThrow`, plus a `use` body that raises or cancels. Fixed cases `cases/resgc.jsonl` (`gen_resgc.py`).

## User function table

`call(fn, v)` first emits `{"ev":"call","fn":fn,"arg":v}`, then applies the function. Lean must implement the same table.

| id | name | argument → result |
|----|------|-------------------|
| 0 | id | x → x |
| 1 | unit | x → unit |
| 2 | inc | nat n → nat n+1 |
| 3 | raise | nat c → raises `UserError(c)` |
| 4 | dup | x → pair(x, x) |
| 5 | incOld | nat n → pair(n+1, n) (for `refModify`: new state, old value) |
| 6 | not | bool b → ¬b |
| 7 | isZero | nat n → bool (n = 0) |
| 8 | fst | pair(a, b) → a |
| 9 | snd | pair(a, b) → b |
| 10 | optInc | `left(_)` → `right(0)`; `right(n)` → `right(n+1)` (track M) |
| 11 | optDel | `left(_)` or `right(_)` → `left(unit)` |
| 12 | optIncOld | x → pair(optInc(x), x) (`left(u)` → pair(`right(0)`, `left(u)`)) |
| 13 | optDelOld | x → pair(`left(unit)`, x) |
| 14 | optRaise | `left(_)` → raises `UserError(0)`; `right(c)` → raises `UserError(c)` |

## Trace events

| event | when |
|-------|------|
| `{"ev":"call","fn":k,"arg":V}` | each user-function call (`delay`, `map`, `refModify`) |
| `{"ev":"fin","op":"onCancel"\|"async","tag":n}` | an `onCancel` or `async` finalizer starts |
| `{"ev":"fin","op":"guaranteeCase","tag":n,"oc":O}` | a `guaranteeCase` finalizer starts, with the outcome |
| `{"ev":"set","ref":i,"v":V}` | after a `refSet` |
| `{"ev":"complete","deferred":i,"v":V,"ok":b}` | after a `deferredComplete` |
| `{"ev":"asyncReg","async":i}` | `async` registration runs |
| `{"ev":"cb","async":i,"i":k}` | callback k of async i is called (before the call) |

## Test case and run modes

Input line: `{"v":1,"id":"…","mode":"replay","choices":[…],"maxSteps":n,"runtime":R,"prog":P}` or `{"v":1,"id":"…","mode":"testcontrol","seed":n,"maxSteps":n,"prog":P}` (`"v":0` too). `maxSteps` default is 10,000.

- `runtime` (optional, replay only, since 2026-11-10): `{"cancelationCheckThreshold":c,"autoYieldThreshold":a}`. The replay runtime uses `IORuntimeConfig().copy(cancelationCheckThreshold = c, autoYieldThreshold = a)`; the Lean side uses `Config` with the same values. Checks as `IORuntimeConfig.scala:33-40`: `c > 0`, `a > 1`, `a mod c = 0` (else a decode error). A small `a` puts an auto-yield after every few run-loop iterations. An auto-yield has the same effect as a `preempt` choice of `Model/SchedP.lean`, so these cases test the preemption transition ([Differential testing](differential-testing.md), "Preempt coverage").

**replay** (primary, decision 3). Scripted `ExecutionContext` and virtual-time `Scheduler` in `IORuntime(ec, ec, scheduler, () => (), config)` (`config` = `IORuntimeConfig()`, or the `runtime` thresholds). The root runs through `unsafeRunFiber`.

- Ready list: tasks in enqueue order. Labels at first enqueue: `f<k>` for IOFibers (root `f0`, then creation order), `x<k>` for external cancelers, `cb<a>.<i>` for callback tasks, `t<k>` for timer tasks.
- A choice `n` runs ready task `n mod size` as one step (one `IOFiber.run()` or one callback/timer task).
- A choice `{"cancel":h}` runs `fiber(h).cancel` as a new fiber `x<k>` at once, as one step (decision 2). It also works when the ready list is empty. An unknown handle gives a `{"cancel":h,"skipped":true}` log entry and no step.
- When the choices run out, the runner picks index 0 (FIFO) and sets `fifoFrom` to that step.
- Time moves only when nothing is ready: all timers with the earliest due time move to the ready list in creation order (log entry `{"advance":ms,"woken":[…]}`).
- Stop: the root has an outcome (after the current task), or `blocked` (nothing ready, no timers), or `fuel` (`maxSteps` reached).

**testcontrol** (secondary). `TestControl.execute(prog, seed = base64(seed as decimal text))`. Loop: `results`; else `tickOne` (one step); if nothing ran, `isDeadlocked` → `blocked`, else `advance(nextInterval)`. At `maxSteps` the outcome is `inconclusive` (decision 4). No external cancel in v0.

Output line: `{"v":0,"id","mode","outcome","trace","steps","time","schedule","fifoFrom","fibers","pending","failures"}`.

- `outcome`: `succeeded`/`errored`/`canceled` of the root, or `blocked`, `fuel`, `inconclusive`, `uncaught` (an exception left a run loop, track N4).
- `schedule`: replay: list of `{"step","ready","pick"|"cancel","task"}` and `advance` entries; testcontrol: `{"seed":n}`.
- `fibers`: fiber handle → task label. `pending`: ready tasks + timers left at the end (a leak signal). `failures`: `reportFailure` calls.
- A bad line gives `{"v":0,"id":…,"error":"decode: …"}`.

## How to run

- Tests: `cd difftest && sbt -batch test` (golden files `cases/*.expected.jsonl`, rerun determinism, hand-checked facts). About 12 s from clean. v1 case files: `syncstep.jsonl`, `resource.jsonl`, `queue.jsonl` (written by `cases/gen_v1.py`), with the calibration witnesses `ss-ce0001-*` (CE-0001 case 4), `res-ce0002-c-*` (CE-0002 case C) and `q-ce0003-a-fifo` (CE-0003 program A, FIFO).
- Update golden files: `sbt -batch -Ddifftest.update=true test`, then review the diff.
- Run cases: `difftest/run.sh FILE.jsonl …` or `… | difftest/run.sh` (stdin). It caches the class path and runs plain `java`: about 4,500 cases/s. `sbt run` does not forward stdin in batch mode.
- Other CE version: `sbt -Dce.version=<version> test`.
- Lean side: `lake build Difftest cediff`, then `lake exe cediff difftest/cases/basic.jsonl`. Compare with Scala: `python3 difftest/py/drive.py check --lean "lake exe cediff" difftest/cases/*.jsonl` (only the input files, not `*.expected.jsonl`).
- Generated cases, driver, shrinker: `difftest/py/` ([Differential testing](differential-testing.md), sections Generator and Driver).
- CI: job `difftest` runs `sbt -batch test` (JDK 21), `python3 difftest/py/selftest.py`, then builds `cediff` and requires agreement (`drive.py check` on the fixed files, `corpus`, `run` on 3 × 2,000 replay cases); the `lean` job runs the Lean side on the fixed case files (`basic`, `sched`, `deferred`, `racesleep`, `syncstep`, `resource`, `queue`, `preempt`).

## Lean side

Code: `tools/Difftest/` (`lean_lib Difftest`, `lean_exe cediff`). It is test code, not part of the `CatsEffectInLean` library.

- `Prog.lean`: AST and decoder. Same rejections as `Json.scala`. Names become de Bruijn indices (0 = innermost; `split` binds `b` at 0, `a` at 1). `seq` becomes left-nested binary `seq`; `seq [p]` is `p`.
- `Translate.lean`: `tr p node env vw` gives the root `Model.IO` term with the same constructor nesting as `Interp.run`. Examples: `canceled` = `Map(Canceled, _ => unit)`; `never` = `IOCont(body)` (`IO.scala:2198`, `Async.scala:168`, `IO.scala:1418-1431`); `guaranteeCase` = `Uncancelable(poll => FlatMap(HandleErrorWith(OnCancel(UnmaskRunLoop(e), fin(canceled)), onError), flatTap))` (`IO.scala:523-530`, `605-606`, `474`, `967-971`); `async` = `FlatMap(ReadEC, ec => IOCont(…))`; `join` = `FlatMap(IO.joinOf t oc, ocVal)`; `refNew` = `Map(Delay(Ref.unsafe v), handle)`.
- State read at build time: `vw` is the `View` when Scala builds the term. `join`/`cancel` read the fiber outcome (`_join`/`_cancel`), `deferredGet` reads the cell. Scala builds three sub-terms eagerly that the model builds later in a closure (the `onCancel` finalizer, the `this` of `guaranteeCase`, the `async` finalizer); these closures capture a snapshot (`snapVal`).
- `Closure.lean`: each Scala lambda is `Fn.user (Clo.encode ⟨node, lam, vals⟩)`: pre-order node number, lambda kind (`Lam`, 57 kinds), captured values. The encoding is lossless (`Clo.decode?`). Format v1: the id is `Codec.nsFn 3 [Clo.encode c]` (namespace 3, an even id), so it never collides with a queue (namespace 1), timeout (namespace 2) or `Resource` (odd) closure id; `Env.libClo?` rejects an id that two mirrors decode.
- `Env.lean`: `denv p id arg vw` runs a closure and returns the model result plus trace events and `reportFailure` calls. `userEnv p : UserEnv` turns the events into `UserEffect.emit` effects (`TraceEv.toVal`).
- `Replay.lean`: runs the root term on `Model.Sched` (`counterMaskModel`, `Config` from the case field `runtime`, else the default) one micro-step at a time, and keeps what Scala prints but the model does not hold: fiber handles (decision 14: handle order of `h.fiberHandle`; a cancel choice maps the handle to the model id when it is used), task labels (`f<k>`, `x<k>`, `cb<a>.<i>`), async ids, the `cb` event of a `later` callback task, and the `failures` list.
- Errors: `UserError(c)` is `Err.code = c + 2`; code 0 is `TypeError`; code 1 is a harness error.
- Trace: `asyncReg`/`cb` events hold the `ContState` id; internal events `handle` (`h.fiberHandle`) and `cbLater` (a `later` callback). The replay glue renumbers asyncs and fibers to the Scala ids.
- `Tests.lean`: 81 `#guard` checks that run during `lake build Difftest`.
- `lake exe cediff [FILE…]` (stdin if no file): one line per case. Replay case with supported ops: the Scala output fields plus `"compare":[…]` (the fields that the driver compares; now all nine). Otherwise `{"v":0,"id","mode","outcome":"unsupported","size":n,"unsupported":[ops]}` (`mode:testcontrol` for testcontrol cases, decision 15) or `{"v":0,"id","error":"decode: …"}`. Exit 1 if a case is rejected. Speed: 2,000 cases in 0.14 s.

**What the model lacks** (these ops are reported as `unsupported`, never guessed). `racePair` and `sleep` run since 2026-11-10 ([Scheduler model](../cats-effect/scheduler-model.md)); the replay glue labels timer tasks `t<k>`, prints `advance` entries, `time`, and counts timers in `pending`:

| Gap | Ops | Needed in the model |
|-----|-----|---------------------|
| testcontrol mode | all | the bounded schedule search with a `complete` flag (decision 15) |
| resource programs read no heap (v1) | resource nodes with eager `join`/`cancel`/`deferredGet` | a `View` argument for `REnv.bind`/`acquire`/`release` |
| `Fn.user` has no captured values | none (workaround) | none (the encoding works); cleaner: `Fn.user id env` |
| `Val` cannot hold an `IO` (`async` returns `Option[IO[Unit]]`, `IO.defer` returns an `IO`) | none (workaround) | none: a marker value, and the next closure rebuilds the term |

## Limits of v0 and v1

- No `IO.blocking`, `evalOn` (`memoize` since format v2, track M). Of `Resource` only `allocatedCase` over `pure`/`eval`/`make`/`flatMap` (no `use`, `allocated`, `map`); of `std` only `Queue.unbounded` (`offer`, `take`, `tryTake`).
- `syncStep` only at the root, and only `G = SyncIO` with `unsafeRunSync` (not `to[IO]`).
- No recursion or loops in the language; programs are finite trees.
- Replay labels only the root and handled fibers by handle. CE-internal fibers (none in v0 ops except the `racePair` pair) get plain `f<k>` labels.
- Testcontrol mode has no external cancel, no virtual time output, no failure list.
- Not tested yet against a `series/3.x` build.

## See Also

- [Differential testing](differential-testing.md)
- [TestControl and schedule replay](../cats-effect/testcontrol.md)
- [Scheduler model (multi-fiber, replay)](../cats-effect/scheduler-model.md)
- [Project plan](project-plan.md)
- [Semantics of CE3](../cats-effect/semantics.md)
- [Agent workflow and review protocol](agent-workflow.md)
- [Semaphore and Mutex model](../cats-effect/semaphore-mutex-model.md)
- [MapRef model](../cats-effect/mapref-model.md)
- [IOLocal model](../cats-effect/iolocal-model.md)
