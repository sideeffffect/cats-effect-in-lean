# Phase 8 batch 8.9 gate and batch 8.10 start (decisions 91–92)

Date: 2026-12-15. Source: review/2026-12-15-review-batch-29.md (head 6932a61), orchestrator decision.

## Batch 8.9 gate

Review batch 29: restated `timeoutTo` `.pos` FAITHFUL (review 28 C2 closed: kernel `fatalCall_breaks`, `uncaughtCall_breaks`); `core.IOLocal.update.errorValue` and `core.IOLocal.modify.errorValue` FAITHFUL (refuted, CE-0144); D1 FAITHFUL stands; queue `seqSpec` rows unchanged (open). Gate PASS on conditions:
- C1: CI green on `8cebcfa` (run 49600878328), including the heavy proofs audit job for `FamChain`, `FamSymRun`, `QueueFam`. Replaces review 28 C1.
- C2: one `paranoid.yml` and one sharded `paranoid-heavy.yml` run on a commit that contains `8cebcfa`. Replaces review 28 C3.

Review 29 note N1 (citation slip in `bugs/CE-0144.yaml`: `IOLocalLens` is at `IOLocal.scala:315-343`) is fixed by the orchestrator in this commit.

## Decision 91: batch 8.10 = tracks N5 and Q5

- Track N5 (search, fifth round). First: CE-0144 follow-up. Audit every `IOFiber.runLoop` case and every runtime callback that calls user code (functions, thunks, finalizers, callbacks) for a missing `try`/`NonFatal` guard, the same root cause as CE-0144. Then the areas N4 did not reach: finalizer order and error handling of `Resource` under cancel, `IO.race`/`both` cancel paths, `Ref.modify`/`MapRef`, and `Dispatcher`/`Supervisor` edge cases not yet covered. Bug ids CE-0145..CE-0149. Codec namespaces 160–164 (check for collisions first; 153 and 154 are taken).
- Track Q5 (proof): continue `std.Queue.Concurrent.seqSpec` from Q4 (`FamChain`, `FamSymRun`, `QueueFam`): put the remaining segments in frame form (Synchronous ops, `cede`, child start and end, the root paths where the child ends during the join, the drain loop, the root start), then write the coupling invariant (review 29 N7: it must keep the chain preconditions true across preemptions), the `MultiFiber.Spec` instance and the theorem. Bug ids CE-0150..CE-0159, codec namespaces 155–159.

## Decision 92: process

The decision 90 rule stays: track K2 (sharded `paranoid-heavy.yml`) gets an independent review of its workflow change before merge. Review batch 30 reviews N5 and Q5 when both are merged.
