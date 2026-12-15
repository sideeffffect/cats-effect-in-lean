# Review batch 28 notes (2026-12-15): Phase 8 batch 8.8 gate

Source: own work of the independent reviewer. Review file: `review/2026-12-15-review-batch-28.md`. Range `9550d58..20f9b8e`. Read only; no build, Lean, sbt or scala-cli run.

## Verdicts

- `core.IO.timeoutTo.uncancelableNoFallback.pos` (restated, open): HOLLOW (narrow). `SourceOutcome` rejects always error, never run the source, never return (kernel), a different value and running the source twice (argument: a body that branches on its new `Ref` cell id). It does not reject a `timeoutTo` that always throws a fatal error: `fatal` (and `uncaught`, `aborted`) summaries are not root results, so `SourceOutcome` is vacuous and the token stays `0` on every input. Review 27 C2 closed in its letter; new C2: compare fatal summaries or add a companion, plus a kernel `fatalCall_breaks`.
- `core.IODeferred.completeOnceWakesAll` (new, open): FAITHFUL (statement). Mirrored `IODeferred` runtime closures; all scripts, cancel of waiting getters, all schedules; `HasCompleter` is a documented precondition (`get` blocks on an empty `Deferred`). Citation slip: sentences at `Deferred.scala:33-41`, not `:32-40`.
- `core.IO.guarantee.unitBracket` (new, open): FAITHFUL (statement). `WellFormed f` is the decision 27 type invariant (no forged handles); it does not exclude a finalizer that raises, cancels, suspends or never returns. Same limit as the twin: no outside cancel in `EqvP`.
- `std.Queue.Concurrent.seqSpec`, `std.Queue.Async.seqSpec`, `core.IO.timeoutTo.uncancelableNoFallback`: note-only changes; last verdicts stand.

## Facts checked

- Citations at v3.7.1: `IO.scala:833-835` (source's outcome), `:840`, `:828-849`, `:490`, `:496-501`, `:338-339`, `:370-371`, `:1826-1830`, `:1824`; `GenTemporal.scala:86`, `:121`; `IODeferred.scala:21-80`, `:71`; `Queue.scala:515` (`require(capacity > 0)`), `:101-103`, `:236-240`.
- `root_init_boundedConc` hypothesis `¬ (bounded == bounded && cap == 0) = true` is exactly the guard of `QC.call (.mkAbs k cap)` (`Std/QueueConcurrent.lean:547-548`), the mirror of `Queue.scala:515`.
- Review 27 N6 closed: blocking segments end in exact states (`offerBlocked`, `takeBlocked`).
- Fixed (not free) parts of the Q3 segments, not listed by the track: `childF` shape, one state cell `[stQ q n]`, exactly one join callback, a two-entry fiber table with the root at index 0, `n = q.length` for the drain loop, `Sched.init` heap for the root start.
- Frame-problem plan accurate; also `ready` and `trace` are written by both fibers; the `boundedConc 0` root path (the `require` throws) needs a case or a harness precondition.
- CI (14:28 UTC): runs on `a1af71d` and `9550d58` cancelled; `213ec3e` queued; `20f9b8e` pending. Track K2 sharded heavy run on `e8dda5d` failed its coverage check ("root union differs from HeavyDecls: extra […AtomicCell.HS.ofId?.eq_1, …AL.ofId?.eq_1]"), kernels skipped; rerun on `71bcf4a` in progress.
- Process: `20f9b8e` was pushed before `selftest.py` (failed `dt < 60` at 71.8 s under load) and `check_heavy_module.sh QueueChild` passed; both passed later on the same tree. Deviation from "do not push if one fails"; nothing else needed beyond CI on `20f9b8e`; the 60 s limit must not change.

## Gate

Batch 8.8: PASS on C1 (CI on `20f9b8e`, replaces review 27 C1), C2 (`.pos`: reject always-fatal before any proof), C3 (both paranoid workflows on a commit with `20f9b8e`, replaces review 27 C3).

## Lesson

- A comparison that skips some summary kinds (here `fatal`, `uncaught`, `aborted`, skipped for an observation-cut reason) leaves a wrong function that always produces a skipped kind. Check the wrong-function test once per skipped kind.
