# Phase 8 batch 8.13 gate and batch 8.14 start (decisions 99–100)

Date: 2026-12-16. Source: review/2026-12-16-review-batch-33.md (head 95de611), CI run list, orchestrator decision.

## Batch 8.13 gate

Review batch 33: `std.Queue.twinSeq` FAITHFUL (statement; stays open, track Q8), `std.Dispatcher.futureHoldsResult` FAITHFUL (statement; open, track N8), `std.Dequeue.zeroCapacityFifo` FAITHFUL (refuted, CE-0148, track N8). Audit: 129 entries, 9 proven, 27 refuted, 93 open. No blockers. Gate PASS on conditions:
- C1: CI green on `0347a04` or a later commit that contains it, with the heavy audit of `DispatcherValue` (and its runs R01–R04), `DequeueZeroFifo`, `MultiFiberProg`, `QueueProgPos`, `QueueProg` and `QueueTwinSeq` (axioms only `propext`, `Classical.choice`, `Quot.sound`). Replaces review 32 C1.
- C2: one `paranoid.yml` and one sharded `paranoid-heavy.yml` run on a commit that contains `0347a04`. The three kernel jobs that are red until the user answers `QUESTIONS.md` Q7 (nanoda shard 0, con-ron shard 1, leanchecker-paranoid on `MutexSeq.nestedSeg`) do not block, if they are the only red jobs and each new module is green on all six kernels. Replaces review 32 C2.

CI facts at the gate (orchestrator, `gh run list`):
- Review 32 C1 is closed: run 49715771495 on `3ad2cc1` is green.
- Track K2 was merged after its independent workflow review (PASS; review/2026-12-16-review-k2-workflow.md) as `277680e`. `paranoid.yml` run 49726401622 on `277680e`: success. Sharded `paranoid-heavy.yml` run 49726404850 on `277680e`: running at the gate.

Review 33 notes, handled here (raw notes and old reviews are not edited):
- N2: the `std.Queue.twinSeq` registry note now says that the public API reaches the Concurrent side of the unbounded pair only through `Queue.unbounded[F]` for an `F` that is not `Async`.
- N4: the `std.Dispatcher.futureHoldsResult` note now says that a Dispatcher that never runs a task also meets the statement, and that `std.Dispatcher.runsOnce` and `std.Dispatcher.noLostSubmission` cover execution.
- N1: given to track Q9 (below).
- N3: given to track N9 (below).
- N5, N6: information only.

## Decision 99: batch 8.14 = tracks Q9 and N9

- Track Q9 (proof): review 33 N1. Register a variant of `std.Queue.twinSeq` for scripts with fewer offers than `intMax` (AGENTS.md section 6: state and settle the property for ordinary inputs), then try to prove it. The Q8 notes name the missing lemma: `o.out` holds only `ev` values (carry `H.out = enc es` through the Q6 core invariants). Test the statement against the real library first. Bug ids CE-0150..CE-0159, codec namespaces 155–159.
- Track N9 (search, ninth round):
  1. Review 33 N3: run the CE-0148 reproducer also with k = 4 (the Lean refutation uses k = 4); base the `ordinary_inputs` text on more than one run and schedule; optionally add a fixed Dequeue variant that shows the cause in the model.
  2. New candidates in modelled areas with the fewest earlier search rounds (round tables in `wiki/methodology/phase8-search.md`), and the finalizer throw-vs-raise candidate if a fixed-twin variant in `Model/Bracket.lean` is cheap.
  Bug ids CE-0149 and CE-0160..CE-0164; codec namespaces 165–169 (check for collisions first).

No track for `QUESTIONS.md` Q7 until the user answers it.

## Decision 100: process

Rules from decisions 90 to 98 stay: any change to a CI gate script or workflow gets an independent check before merge (no check, kernel, threshold or sample size dropped). Review batch 34 reviews Q9 and N9 when both are merged. Track briefs say: cite source lines at `v3.7.1` with `git show v3.7.1:<path>`.
