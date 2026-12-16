# Review batch 29 notes (2026-12-15): Phase 8 batch 8.9 gate

Source: own work of the independent reviewer. Review file: `review/2026-12-15-review-batch-29.md`. Range `9e3c034..8cebcfa`. Read only; no build, Lean, sbt or scala-cli run.

## Verdicts

- `core.IO.timeoutTo.uncancelableNoFallback.pos` (restated, open): FAITHFUL (statement). Third conjunct `PlainInput env body → isFatalOrUncaught o.summary = false`. Kernel `fatalCall_breaks` and `uncaughtCall_breaks` reject the always-fatal and always-uncaught `timeoutTo` on a plain input. `PlainInput` only guards the third conjunct: no fatal user throw (ordinary input), no `Local` (`private[effect]`, not in this row's library), no library closure in user programs (conservative type invariant; it also drops nested `timeoutTo` from the third conjunct). Review 28 C2 closed.
- `core.IOLocal.update.errorValue`, `core.IOLocal.modify.errorValue` (new, refuted, CE-0144): FAITHFUL. Mirror of `IOLocal.scala:152-209`, `:285`, `:302-309`; run-loop `Local` without `try` (`IOFiber.scala:1058-1063`). Fixed twin `get.map(f).flatMap(set)` gives `Errored`; four kernel wrong functions rejected.
- `core.IODeferred.completeOnceWakesAll`: citation fixed (`Deferred.scala:33-41`); FAITHFUL stands.
- `std.Queue.Concurrent.seqSpec`, `std.Queue.Async.seqSpec`: note-only changes, accurate; last verdicts stand.

## Facts checked

- Citations at v3.7.1: `IOLocal.scala:152`, `:158`, `:164`, `:170-171`, `:179-183`, `:195`, `:208`, `:241`, `:285`, `:302-309`, `:333`; `IOLocalLens` is at `:315-343` (the record says `:312-341`); `IOFiber.scala:1058-1063`, `:280-286`; `IO.scala:2318-2321`, `:1560`; `package.scala:82-85`; `WorkerThread.scala:376-379`; `SyncRef.scala` (jvm-native) `:65-72`, `:86-95`; `Ref.scala:99`, `:104`.
- Every other user-code call in `IOFiber.runLoop` (`Delay`, `Uncancelable` body, `Blocking`) has a `try`; `Local` is the only one without.
- `gh search issues --repo typelevel/cats-effect`: "IOLocal throw", "IOLocal update exception", "Local exception run loop": 0 results.
- `ConcAny` contains `boundedConc cap` only with `1 ≤ cap` (`Props/Phase7/Queue.lean:415-425`).
- `FChain` steps hold only for frames with the precondition `P`; `regR` (`outcome := none`) equals the old entry under `P`. The coupling invariant must keep `P` across preemptions.
- `QueueChild`, `QueueSegs`, `FamChain`, `FamSymRun`, `QueueFam` are not matrix entries (`heavy_closure.py --matrix`); the aggregate "Heavy proofs audit" job builds them.
- CI (17:22 UTC): runs on `20f9b8e` and `9e3c034` cancelled; `c10be6e` in progress (all jobs green except the aggregate audit, in progress); `8cebcfa` pending. K2 sharded heavy run on `71bcf4a`: one shard in progress.
- Registry recount: 124 entries, 7 proven, 23 refuted, 94 open.

## Gate

Batch 8.9: PASS on C1 (CI green on `8cebcfa`, replaces review 28 C1) and C2 (both paranoid workflows on a commit with `8cebcfa`, replaces review 28 C3).

## Lesson

- An uncaught exception that stops the whole model run is a model convention, not the real behaviour (the real runtime drops one fiber). A refutation with one fiber transfers; a property about other fibers after the escape does not.
- A companion hypothesis is acceptable when it guards only the companion conjunct and restricts user input, not the library code under test.
