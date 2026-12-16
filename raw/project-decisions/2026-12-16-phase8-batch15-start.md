# Phase 8 batch 8.14 gate and batch 8.15 start (decisions 101–102)

Date: 2026-12-16. Source: review/2026-12-16-review-batch-34.md (head 3eac7c2), CI run list, orchestrator decision.

## Batch 8.14 gate

Review batch 34: `std.Queue.twinSeq.ordinary` FAITHFUL (proven, track Q9); `std.Hotswap.swapReturnsOwn` FAITHFUL (refuted, CE-0149, track N9); `std.Queue.Concurrent.seqSpec`, `std.Queue.Async.seqSpec` and `std.Dequeue.zeroCapacityFifo` stay FAITHFUL after the Q9 and N9 changes. Audit: 131 entries, 10 proven, 28 refuted, 93 open. No blockers. Gate PASS on conditions:
- C1: CI green on `dfeefc7` or a later commit that contains it, with the heavy audit of `QueueTwinSeqOrdinary`, the changed Q6/Q7/Q8 modules, `HotswapSwapOwn` (with its common module and the `R_own_*` runs), `DequeueZeroFifoFixed` and the review 33 modules (axioms only `propext`, `Classical.choice`, `Quot.sound`). Replaces review 33 C1, which is not met: the CI runs on `0347a04`, `2a023c0` and `ba40aa5` were cancelled by newer pushes (the CI concurrency group keeps one pending run, the newest).
- C2: one `paranoid.yml` and one sharded `paranoid-heavy.yml` run on a commit that contains `dfeefc7`. The three kernel jobs that are red until the user answers `QUESTIONS.md` Q7 do not block, if they are the only red jobs (each recorded with its log line) and each new or changed module is green on all six kernels. Any other red job is a blocker. Replaces review 33 C2.

Local evidence before the pushes (orchestrator): the full check chain passed for each merge; `check_heavy_module.sh` passed on the 28 heavy roots that import a file changed by Q9, and on `DequeueZeroFifoFixed` and `HotswapSwapOwn` for N9.

Review 34 notes, handled here (raw notes and old reviews are not edited):
- N2: the `possible_fix` of `bugs/CE-0149.yaml` is corrected: the earlier sketch made the lock wait uncancelable; the new sketch keeps the allocated value in a cell (not verified).
- N1, N3, N5: given to the batch 8.15 tracks (below).
- N4, N6: information only.

## Decision 101: batch 8.15 = tracks Q10 and N10

- Track Q10 (proof):
  1. Review 34 N1: register and settle the row "the bounded and the dropping twins agree on every script" (no bound on adds), which the Q9 proof already nearly gives.
  2. Then prove the strongest open row that the Q6–Q9 tools reach (for example `std.Dispatcher.futureHoldsResult`, or another open Queue, Semaphore or Mutex row); rank the candidates first and record the ranking.
  Bug ids CE-0150..CE-0159, codec namespaces 155–159.
- Track N10 (search, tenth round):
  1. Review 34 N3: add a fixed twin of `Hotswap#swap` (the one-lock `swap` of v3.6.4, `Hotswap.scala:136` at v3.6.4) to the model and show that it meets `hsSwapOwn` on the refuting runs.
  2. Review 34 N5: settle the finalizer throw-vs-raise candidate (tracks N8 and N9 notes). Either add the fixed-twin variant to `Model/Bracket.lean` (then run `check_heavy_module.sh` on every heavy module that imports it) and settle a registered row, or record a decision with reasons why the candidate is left.
  3. New candidates in modelled areas with the fewest earlier search rounds.
  Bug ids CE-0160..CE-0164; codec namespaces 165–169 (check for collisions first).

No track for `QUESTIONS.md` Q7 until the user answers it.

## Decision 102: process

Rules from decisions 90 to 100 stay. Review batch 35 reviews Q10 and N10 when both are merged. Track briefs say: cite source lines at the pinned tag with `git show <tag>:<path>`.
