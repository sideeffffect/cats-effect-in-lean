# Queue and timeout model (CE-0003)

> Sources: Cats Effect source at v3.7.1 (`Queue.scala:105-106`, `:160-167`, `:871-988`; `UnsafeUnbounded.scala:23-113`; `IO.scala:795-860`, `:1353-1368`, `:1418-1431`, `:1996-2104`; `Sync.scala:61-62`; `Async.scala:168`; `Outcome.scala:73-74`); own Lean work and scala-cli run, 2026-11-10; `IOFiber.scala:142-195`, `:959`, `:979`, `:1386-1389`, `GenTemporal.scala:73-148` (track N2, 2026-12-15)
> Raw: [Review batch 29 notes](../../raw/project-decisions/2026-12-15-review-batch-29-notes.md), [Review batch 28 notes](../../raw/project-decisions/2026-12-15-review-batch-28-notes.md), [Track N2 notes](../../raw/project-decisions/2026-12-15-phase8-track-n2-notes.md); [Track N3 notes](../../raw/project-decisions/2026-12-15-phase8-track-n3-notes.md); [Review 2 fixes notes](../../raw/cats-effect/2026-11-10-review2-ce0001-ce0004-notes.md); [Queue and timeout notes](../../raw/cats-effect/2026-11-10-queue-timeout-notes.md); [Calibration reproducers notes](../../raw/cats-effect/2026-11-10-calibration-reproducers-notes.md); [Review 1 fixes notes](../../raw/project-decisions/2026-11-10-review1-fixes-notes.md)

## Overview

The second refuted property. `Queue.take.timeout(d)` in a fiber that another fiber cancels loses an element. The model mirrors `UnboundedAsyncQueue` (the queue that `Queue.unbounded` gives for `IO`), `IO#timeout`/`timeoutTo` and `IO.never`, on top of the existing `RacePair`, `Sleep`, `_cancel` and `_join` mirrors. The FIFO schedule of the model already loses the element. Status of the record: draft, waits for review.

## Files

| File | Content |
|---|---|
| `Model/Codec.lean` | The one closure codec (decision 31): `Val ↔ Nat` bit-string code, roundtrip theorem, `cloVal ns tag fields`, `libFn` (odd id), `userFn` (even id) |
| `Std/Queue.lean` | `QLam` (15 library closures, `toVal`/`ofFields`), `call`, `newIO`, `offerIO`, `tryTakeIO`, `takeIO`; `UnsafeUnbounded` as `Ref` cells |
| `Model/Timeout.lean` | `TLam` (11 library closures), `timeoutIO src d`, `neverIO`, `fallbackIO`; source given by `srcIO : Val → IO` (`src = Val.ref q`) |
| `Props/Calibration/QueueTimeout.lean` | Program A (`PLam`, user closures with even ids), `dispatch` (odd: namespace 1 queue, 2 timeout; even: namespace 3 program), `isLib`, `takeTimeoutNoLostElement` |
| `Proofs/Calibration/QueueTimeout.lean` | `cx_run` (`decide +kernel`), `cx_wellFormed`, `takeTimeoutNoLostElement_refuted` |

No existing model file changed. Library code is written over the public API, so it is `UserEnv` code, not a new `RtFn` case.

## Mirror rules used

- `F` = `IOAsync`: `delay` = `Delay`; `uncancelable` = `Uncancelable`; `defer` = `flatMap(delay(thunk))(x => x)` (not overridden); `asyncCheckAttempt`/`async` = `IOCont(body)`; `*>` = `flatMap(_ => that)`; `poll(fa)` = `UnmaskRunLoop`.
- A thunk that returns an `IO` returns a `Val` code; the `x => x` function builds the `IO`. One run-loop iteration, as in Scala.
- Arguments of `*>` are built eagerly. In `timeoutTo`, `f.cancel` and `f.join` read the fiber fields in the same call (snapshot captured).
- Queue state: `Ref` `q` = buffer, `q + 1` = takers. Cleared taker cells stay in the list (`clear()` nulls the data); `notifyOne` skips them.
- `var received` / `var result` = one new `Ref` cell.
- Atomicity: one user call is one step (one thread, as `TestControl`).

## Property and counterexample

- Closures capture handles as handle values (`Val.ref q`, `Val.cont s`, `Val.poll m p`, `Val.fiber c`), so `WellFormed` sees them in the id.
- `takeTimeoutNoLostElement`: hypothesis `WellFormed isLib [] env (progA xs d s)` (decision 27); for all `xs`, `d`, `s` and pick schedules, program A (`Queue.unbounded`; `q.take.timeout(d).start`; `sleep s`; offer `xs`; `consumer.cancel`; `join`; drain with `xs.length` `tryTake` calls) that ends `Succeeded` returns each element exactly once (`List.Perm`). No other hypotheses. Promise: undisputed invariant "no lost element"; support `IO.scala:800-802` and the `notifyAnyway` comment `Queue.scala:936-940`. Not `Queue.scala:365-366`: that comment is about the `Synchronous` queue (review batch 2).
- Witness: `xs = [42]`, `d = 1000`, `s = 1`, FIFO (empty choice list). After `offer` wakes the `take` racer and `consumer.cancel` takes over the consumer, the racer takes `42` and completes; its race callback loses against the cancel (`IOFiber.scala:711-715`); the `racePair` finalizer cancels both children; `join` = `Canceled`, `tryTake` = `None`.
- A schedule that runs the cancel fiber of the racer first gives `Some(42)`: the statement is not trivially false.
- The witness is well-formed (`cx_wellFormed`): the start program by `decide +kernel`; each `PLam` case by `call_ok` (uses `q` and `consumer` only after it got them; reads only the outcome of `consumer`). The proof needs the codec roundtrip `natToVal_valToNat`.

## CE-0143: timeout of an uncancelable source (Phase 8 batch 8.7, track N2)

Scaladoc `IO.scala:807` ("If the source effect is uncancelable, a `TimeoutException` will never be raised") and `:840` ("If the source in uncancelable, `fallback` will never be evaluated"); the kernel twins `GenTemporal.scala:86`, `:121` say the same.

- Statement `Props/Phase8/TimeoutUncancelable.lean` (harness namespace 152): root `IO.ref(0).flatMap(t => IO.uncancelable(k).timeoutTo(d, t.set(1)))`; `k` is user code that ignores the poll and returns any body (`constProg`). The fallback code is the token handle, so user code cannot name the fallback. Claim: the token stays `0`. Hypotheses: `HEnv` (the harness and timeout closures run as mirrored), `WellFormed`.
- Refuted (`Proofs/Phase8/TimeoutUncancelable.lean`, kernel, seconds): body `IO.unit`, `d = 0`, choices `pick 0, 1, 1, 1`. `IO.sleep(0)` is `IO.cede` (`IOFiber.scala:959`, `:979`); the sleep fiber completes before the source fiber runs; `f.cancel` on the unstarted fiber sets `canceled` and joins; `execR` completes it `Canceled` (`IOFiber.scala:1386-1389`); `oc.fold(fallback, …)` runs the fallback.
- Ordinary inputs `d > 0`: open (`core.IO.timeoutTo.uncancelableNoFallback.pos`). Witness: body `IO.sleep(5)`, `d = 1`. Wrong function (fallback without `f.cancel *> f.join`) writes the token. `tosmoke`: 0 violations in 225,123 runs with `d > 0`. Limit: model time moves only when nothing is ready, so a positive timer never fires before a ready fiber runs; with real time it can (not observed).
- Real library: `reproducers/CE-0143` (TestControl: 53 of 200 seeds for `timeout(0)` and `timeoutTo(0)`, 0 for 1 ms; v3.7.1 and series/3.x); default runtime 10 of 20,000 (`spikes/timeout-uncancelable/Probe.scala`).
- Low priority, maybe intended (likely) for the runtime part: cancel before the first run is by design (#4488, PR #3123); the sentence has no "ignoring races" hedge, unlike `GenSpawn#never`.
- Review batch 27 ([review](../../review/2026-12-15-review-batch-27.md)): the refuted row is FAITHFUL (`d = 0` is an edge input of ordinary use; no upstream duplicate). The `.pos` row is HOLLOW: its conclusion is only "token 0", so a `timeoutTo` that always errors or never runs the source meets it. Fix (condition C2): add "will return the source's outcome" (`IO.scala:833-835`), for example outcome inclusion in the program without the timeout.
- Batch 8.8, track N3 (C2 done): `.pos` restated. Conclusion: token `0` and `SourceOutcome`: if the run ends with a root result (`done` or `blocked`), the source alone (`rootSrc k = IO.ref(0).flatMap(_ => IO.uncancelable(k))`) has a run with the same summary, up to the names of runtime objects (`resultKey` erases fiber, `Ref`, `Deferred`, poll and continuation ids: the `timeoutTo` run allocates two more fibers). Emitted values, `Ref` cells, reports and `fatal`/`uncaught`/`aborted` summaries are not compared: fibers that `body` started can run between the end of the source fiber and the end of the root only with `timeoutTo` (an observation-cut artefact). Kernel wrong functions on body `IO.pure(7)`, `d = 1`: always error, never run the source, never return (`errCall_breaks`, `unitCall_breaks`, `neverCall_breaks`; `src7_summary` shows that the source alone ends `Succeeded(7)` for all fuel and pick lists). `tosmoke` (sampled check: the same schedule, FIFO, 40 random source schedules, on a miss 3000 more): 225,123 runs with `d > 0`, 0 token violations, 0 outcome misses; the three wrong functions break 225,123 / 103,948 / 200,335 runs. Without the escalation step, the first 83,000 seeds gave 4 sampling misses (rare `racePair` orders; each found by the escalation). Still open (no simulation lemma for a body with fibers).
- Review batch 28 ([review](../../review/2026-12-15-review-batch-28.md)): the restated `.pos` row is still HOLLOW, with a narrower hole. `SourceOutcome` rejects always error, never run the source, never return (kernel), a different value and running the source twice (argument: a body that branches on its new `Ref` cell id). It does not reject a `timeoutTo` that always throws a **fatal** error: `fatal`, `uncaught` and `aborted` summaries are not root results, so `SourceOutcome` is vacuous and the token stays `0`. Fix (condition C2): compare these summaries too, or name a companion (no fatal user call → no fatal end), plus a kernel `fatalCall_breaks`. Review 27 N1/N2 (citations, duplicate queries) are fixed.
- Batch 8.9, track N4 (review 28 C2 done): third conjunct `PlainInput env body → isFatalOrUncaught o.summary = false`. `PlainInput`: the body and every program that user code returns have no fatal `Error`, no `Local` and no library closure (except the body of `IO.never` in its `IOCont`), and no user call throws a fatal error. Library closures are excluded because the model calls one with a wrong argument by a fatal ill-typed marker (`999999`); Scala types forbid that call. `aborted` is a model stop, not a Scala behaviour, so it is not in the claim. Witness: `pos_satisfiable'` (`pos_plain`). Kernel wrong functions on body `IO.pure(7)`, `d = 1`, FIFO: `fatalCall` (always throws fatal 78) ends `fatal`, `uncaughtCall` (a `Local` that throws) ends `uncaught` (`fatalCall_breaks`, `uncaughtCall_breaks`). `tosmoke 200000 0` and `100000 7000000`: 225,123 plain runs with `d > 0`, 0 fatal or uncaught; the two new wrong functions break all of them. Scala smoke (`SmokeOutcome.scala`, TestControl, counts fatal and other exceptions): see the track N4 raw note. Still open.
- Review batch 29 ([review](../../review/2026-12-15-review-batch-29.md)): the `.pos` row is **FAITHFUL** (statement, open). Kernel `fatalCall_breaks` and `uncaughtCall_breaks` reject the always-fatal and always-uncaught `timeoutTo`; `PlainInput` guards only the third conjunct and restricts user input (no fatal user throw; no `Local`, which is `private[effect]`; no library closure). Limit: the third conjunct does not cover a body with a well-typed nested `timeoutTo` (N2); "run the source twice" still has no kernel check (N3).
- Related, not stated: #4731 (open): the fallback of `timeoutTo` runs masked (`IO.scala:852-857`, the fallback is inside the `uncancelable` region).

## Gotchas

- `IO.never` is `async(_ => pure(Some(unit)))` (a finalizer `IO.unit`), not `pure(None)`.
- A `2^a * (2b + 1)` list code explodes for nested codes (towers of 2). Bit interleaving also grows: its bit length doubles at each nesting level. The project now uses the linear bit-string code of `Model/Codec.lean` (decision 31); the CE-0003 proof went from 0.93 s to 1.11 s.
- The FIFO model schedule is not a `TestControl` seed. `TestControl` seed 0 does not lose, seed 1 does.

## Open points

- Difftest (format v1, [differential testing](../methodology/differential-testing.md)): of the 58,957 agreeing cases, `queueNew` 9.0 %, `queueOffer` 5.8 %, `queueTake` 8.3 %, `queueTryTake` 6.1 %, `timeout` 12.5 % (`tpl_queue` is the CE-0003 shape). The fixed case `q-ce0003-a-fifo` replays the Lean FIFO schedule on the real library: `left unit`, join `canceled`. Below the 50,000-per-op level. `timeoutTo` with a user fallback was not mirrored at first (1,043 unsupported cases; review batch 2). Outdated since 2026-11-10: `Timeout.timeoutToIO` runs in the difftest (68,647 agreeing cases, [differential testing](../methodology/differential-testing.md)); row `core.IO.timeoutTo` is `modelled` since track N2 (CE-0143).
- Fixed twin (decision 39): not done. Draft PR #4710 rewrites `IOFiber` cancelation (no finalizer stack, `onCancelGraceful`), so no small twin exists. Plan in `bugs/CE-0003.yaml` (`lean.fixed_twin`).
- Not modelled: `tryOffer`, `size`, bounded/dropping/circular queues, the `Concurrent` queues, `timeoutAndForget`, `Duration.Inf`.
- Program B of the reproducer (nested `timeout`, no outside cancel) is not stated in Lean.

## See Also

- [Queue families model (Phase 7)](queue-families-model.md): the `Concurrent` and `Async` families as twins (this v1 mirror stays for CE-0003)
- [race, both and fiber leaks](race-both-model.md) (`timeout` no-leak statement)
- [Phase 8 search](../methodology/phase8-search.md) (track N2: CE-0143)

- [Bug history](bug-history.md)
- [Scheduler model (multi-fiber, replay)](scheduler-model.md)
- [SyncIO and syncStep model](syncio-and-syncstep-model.md)
- [Outcome sets, Eqv and the IO laws](../semantics/outcome-equivalence.md)
- [Kernel evaluation of the model](../lean/kernel-evaluation.md)
- [Registry and audit](../methodology/registry-and-audit.md)
