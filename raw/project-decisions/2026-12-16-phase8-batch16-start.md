# Phase 8 batch 8.15 gate and batch 8.16 start (decisions 103–104)

Date: 2026-12-16. Source: review/2026-12-16-review-batch-35.md (head ca50794), CI run list, orchestrator decision.

## Batch 8.15 gate

Review batch 35: `std.Queue.twinSeq.finite` FAITHFUL (proven, track Q10); `core.IO.guaranteeCase.finalizerErrorKeepsPrimary` FAITHFUL (refuted, CE-0160, track N10); `std.Hotswap.swapReturnsOwn` stays FAITHFUL with the fixed twin variant 51. Audit: 133 entries, 11 proven, 29 refuted, 93 open. No blockers. Gate PASS on conditions:
- C1: CI green on `7e1ec65` or a later commit that contains it, with the heavy audit of `QueueTwinSeqFinite`, `HotswapSwapOwnFixed` (with `R_fix_ref`, `R_fix_clr`), all modules of reviews 33–34, and the light module `FinalizerThrowRaise` (axioms only `propext`, `Classical.choice`, `Quot.sound`). Replaces review 34 C1 (run 49752443708 on `dfeefc7` still in progress at the gate; run 49773529502 on `7e1ec65` pending).
- C2: one `paranoid.yml` and one sharded `paranoid-heavy.yml` run on a commit that contains `7e1ec65`. Only the three kernel jobs that wait for `QUESTIONS.md` Q7 may be red, each recorded with its log line, and each new or changed module must be green on all six kernels. Replaces review 34 C2.

CI facts at the gate (orchestrator): sharded `paranoid-heavy.yml` run 49726404850 on `277680e` still runs; so far only "Kernel nanoda, shard 0" failed (expected, Q7 item 1); "Kernel con-ron, shard 1" still runs. leanchecker-paranoid on shard 6 did not fail in this run (Q7 item 3 is flaky).

Local evidence before the pushes (orchestrator): the full check chain passed for each merge; `check_heavy_module.sh` passed on `HotswapSwapOwnFixed` (N10) and on the 29 heavy roots that import `Props/Phase7/Queue.lean` (Q10).

Review 35 notes, handled here (raw notes and old reviews are not edited):
- N1: `bugs/CE-0160.yaml` `promised_by` now quotes both parts of the `IO#bracket` Scaladoc (`IO.scala:305-324` at v3.7.1): the first sentence matches the throw form, the example matches the raise form.
- N2: given to track N11 (below).
- N5: taken up by track Q11 (below).
- N3, N4, N6: information only.

## Decision 103: batch 8.16 = tracks Q11 and N11

- Track Q11 (proof, first part of a multi-track job; reviews 34–35 ranking, review 35 N5): make the one-child coupling core (`QueueConcCore.outcomes_of_child`, the family chains, `concProgress`/`asyncProgress`) generic in the harness, so that it no longer depends on the Queue harness closures (`QH`). Keep the types of every proven theorem unchanged (`concSeqSpec_proven`, `asyncSeqSpec_proven`, `twinSeqOrdinary_proven`, `twinSeqFinite_proven`). Milestone: the Queue proofs go through the generic core, and a Dequeue harness (`DH`) instance of the child interface exists with its first segments. Record the plan for the remaining tracks toward `std.Dequeue.queueTwin` and `std.Dequeue.seqSpec`. Bug ids CE-0150..CE-0159, codec namespaces 155–159.
- Track N11 (search, eleventh round):
  1. Review 35 N2: the entry `core.IO.guaranteeCase.finalizerErrorKeepsPrimary` lists `core.IO.bracketCase` in `rows`, but the statement runs only `guaranteeCaseIO`. Add a `bracketCaseIO` case and settle it, or remove that row from the entry and from `inventory/inventory.csv`.
  2. New candidates in modelled areas with the fewest earlier search rounds.
  Bug ids CE-0161..CE-0164; codec namespaces 167–169 and 170–174 (track N10 used 165 and 166; check for collisions first).

No track for `QUESTIONS.md` Q7 until the user answers it.

## Decision 104: process

Rules from decisions 90 to 102 stay. Review batch 36 reviews Q11 and N11 when both are merged. A refactor of proven modules (Q11) must keep each theorem type; the reviewer checks this with `git diff` of the theorem statements.
