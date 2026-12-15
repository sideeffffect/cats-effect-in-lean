# Phase 8 batch 8.8 gate and batch 8.9 start (decisions 89–90)

Date: 2026-12-15. Source: review/2026-12-15-review-batch-28.md (head fd6660e), orchestrator decision.

## Batch 8.8 gate

Review batch 28: D1 and G1 statements FAITHFUL (open); restated `timeoutTo` `.pos` HOLLOW (narrow: an always-fatal `timeoutTo` satisfies it, because `SourceOutcome` does not compare fatal, uncaught and aborted summaries). Gate PASS on conditions:
- C1: CI green on `20f9b8e` (run 49561711175) or a later docs-only commit that contains it.
- C2: `.pos` rejects an always-fatal `timeoutTo` (compare fatal and uncaught summaries, or a companion row), with a kernel `fatalCall_breaks`, before any proof attempt.
- C3: one `paranoid.yml` and one sharded `paranoid-heavy.yml` run (after the K2 workflow review) on a commit that contains `20f9b8e`.

Process note (review 28, finding 6): the orchestrator pushed `20f9b8e` before `selftest.py` and `check_heavy_module.sh QueueChild` had passed (a pipe through `tail` hid the exit codes). Both passed later on the same tree. Fix: the pre-push script now retries `selftest.py` inside the script and never pipes a check through `tail` before the push decision.

## Decision 89: batch 8.9 = tracks N4 and Q4

- Track N4 (search, fourth round): close review 28 C2; fix the D1 citation (`Deferred.scala:33-41`); then new candidates in areas with few rows so far (ranked by bug yield: `Resource` combinators and finalizer order under cancel, `IO.race`/`both` cancel paths, `Ref.modify`/`MapRef`, `Dispatcher` and `Supervisor` edge cases not yet covered). Bug ids CE-0144..CE-0149, codec namespaces 153–154.
- Track Q4 (proof): the frame-problem coupling invariant for `std.Queue.Concurrent.seqSpec` (per-fiber views with free cell indices, handles and list suffixes; add `ready` and `trace` to the views; cover `boundedConc 0`), the `MultiFiber.Spec` instance and the theorem. Bug ids CE-0150..CE-0159, codec namespaces 155–159.

## Decision 90: K2 review before merge

When track K2 reports, an independent reviewer checks its workflow change (no kernel dropped, no module or constant skipped, shard coverage check sound) before the merge.
