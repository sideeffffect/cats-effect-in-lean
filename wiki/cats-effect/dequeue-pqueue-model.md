# Dequeue and PQueue model, CE-0120, CE-0121

> Sources: Cats Effect v3.7.1 (`std/.../Dequeue.scala`, `std/.../PQueue.scala`, `std/.../QueueSink.scala`, `std/.../QueueSource.scala`, `std/.../internal/BankersQueue.scala`, `std/.../internal/BinomialHeap.scala`); own Lean, difftest, kernel and reproducer runs, 2026-12-14
> Raw: [Track D notes](../../raw/cats-effect/2026-12-14-track-d-dequeue-pqueue-notes.md); [Track D notes 2: CE-0121, smoke, run limits](../../raw/cats-effect/2026-12-14-track-d-ce0121-notes.md); [Track D notes 3: Queue gap, merge with track M](../../raw/cats-effect/2026-12-14-track-d-queue-trytaken-gap.md); [Review batch 20 notes](../../raw/project-decisions/2026-12-14-review-batch-20-notes.md)

## Overview

Phase 7, batch 7.4, track D. Mirrors of `std.Dequeue` (`BoundedDequeue` on `BankersQueue`; `unbounded` = `bounded(Int.MaxValue)`) and `std.PQueue` (`PQueueImpl` on `BinomialHeap`) with `F = IO`, every public method (both ends, `reverse`, `size`, the batch methods `tryOffer*N`, `tryTake*N`). Difftest ops `dq*`, `pq*` (format v2). 15 registered statements: 12 `open` with kernel-checked satisfying runs and wrong functions, 3 `refuted` (CE-0120; CE-0121 twice). The decision 63 battery is complete (88 rows). Codec namespaces 120 (Dequeue), 122 (PQueue), 124 (harness).

## Files

| File | Content |
|---|---|
| `CatsEffectInLean/Std/Dequeue.lean` | Mirror (`DL` closures, `opIO`, `newIO`); variants `vcode i w` and the fixed twin `vFixed = 50` |
| `CatsEffectInLean/Std/PQueue.lean` | Mirror (`PL` closures, binomial heap as `Val` trees); variants; `natLe` |
| `CatsEffectInLean/Props/Phase7/Dequeue.lean` | Harness (one for Dequeue, PQueue and the track Q twin), the 13 statements |
| `CatsEffectInLean/Proofs/Phase7/DequeueFrontN.lean` | `dqAtFront_refuted` (CE-0120, default build) |
| `Proofs/Phase7/DequeueTakeN.lean` | `dqNoLoss_refuted`, `pqNoLoss_refuted` (CE-0121, default build) |
| `Proofs/Phase7/DequeueFrontNFixed.lean` | Fixed-twin check (lean_lib `TwinChecks`) |
| `Proofs/Phase7/DequeueDefs.lean` | Break lemmas `dq_breaks`, `pq_breaks`, `noLoss_breaks`, `noLossOps_breaks`, ... (default build) |
| `Proofs/Phase7/DequeueBattery{A,B,C}.lean`, `DequeueWitness.lean` | Kernel runs (lean_lib `HeavyProofs`, decision 69) |
| `tools/DqSmoke/Main.lean` | `lake exe dqsmoke`: random-schedule smoke of the statements |
| `difftest/cases/gen_dequeue.py`, `dequeue.jsonl` | 30 fixed difftest cases |

## Mirror facts

- `bounded(0)` is allowed (`assertNonNegative`): every `offer` blocks until a taker comes, every `tryOffer` answers `false`.
- `BoundedDequeue._take` releases one offerer in its second case without the `size - 1 < capacity` check of `Queue`'s `AbstractQueue` (Queue.scala:437-446). With one fiber the results are the same (statement 8, `queueTwin`).
- `PQueueImpl.take` has no `notifyNextTaker`: `await = (poll(taker.get) *> poll(take)).onCancel(cleanup.flatten)` (P:119-156).
- Ties: the `PQueue` Scaladoc (P:230-231) leaves the order of equal priorities undefined. `pqSeqSpec` therefore needs an antisymmetric order on the offered elements (equal priority = equal value).
- `BankersQueue` and `BinomialHeap` were read line by line; no defect found.

## Statements

| # | Entry | Status | Satisfying run / wrong function (`DequeueWitness`) |
|---|---|---|---|
| 1 | `std.Dequeue.seqSpec` | open | `dqSeq_sat`; battery A, B (58 rows) |
| 2 | `std.Dequeue.tryOfferFrontN.atFront` | **refuted** (CE-0120) | `dqAtFront_refuted`; fixed twin `DequeueFrontNFixed.all_checks` |
| 3 | `std.Dequeue.noLoss` | **refuted** (CE-0121) | `dqNoLoss_refuted` (`DequeueTakeN`) |
| 3b | `std.Dequeue.noLossNoTakeN` | open | `dqNoLoss_sat`; `takeFront` doubles |
| 4 | `std.Dequeue.noDup` | open | `dqNoDup_sat`; `offerBack` doubles |
| 5 | `std.Dequeue.fifo` | open | `dqFifo_sat`; `offerBack` doubles |
| 6 | `std.Dequeue.noDeadlock` | open | `dqNoDeadlock_sat`; `bounded` hangs |
| 7 | `std.Dequeue.takerLiveness` | open | `dqLive_sat`; `offerBack` drops |
| 8 | `std.Dequeue.queueTwin` | open | `dqTwin_sat`; `takeFront` drops differs |
| 9 | `std.PQueue.seqSpec` | open | `pqSeq_sat`; battery C (30 rows) |
| 10 | `std.PQueue.noLoss` | **refuted** (CE-0121) | `pqNoLoss_refuted` (`DequeueTakeN`) |
| 10b | `std.PQueue.noLossNoTakeN` | open | `pqNoLoss_sat`; `take` doubles |
| 11 | `std.PQueue.noDup` | open | `pqNoDup_sat`; `offer` doubles |
| 12 | `std.PQueue.noDeadlock` | open | `pqNoDeadlock_sat`; `bounded` hangs |
| 13 | `std.PQueue.takerLiveness` | open | `pqLive_sat`; `offer` drops |

Statements 3–7, 3b and 10–13, 10b quantify over all scripts, cancel plans, capacities and `PChoice` schedules; the PQueue ones also over every order `le` (no order law needed).

## CE-0120

`Dequeue#tryOfferFrontN(list)` puts only the first element at the front; the rest go to the back. The recursion of `_tryOfferN` (D:497) calls `tryOfferN(t)` = `QueueSink.tryOfferN(t, tryOffer)`, and `tryOffer` = `tryOfferBack`. Real output: after `offerBack(0)`, `tryOfferFrontN(List(1, 2, 3))` drains `1, 0, 2, 3` (v3.7.1 and series/3.x `de84c01`). Priority low (a convenience method, no race). Record: `bugs/CE-0120.yaml`; reproducer `reproducers/CE-0120/Repro.scala`.

## CE-0121

A canceled `tryTake*N` loses elements. `Dequeue#_tryTakeN` (D:359-377) and the default `QueueSource.tryTakeN` (`QueueSource.scala:61-77`, used by `PQueue`) loop over `tryTake` with no mask. A cancel between two steps drops the accumulator: the elements are out of the queue and nobody has them. The atomic test pattern `uncancelable(poll => poll(op).map(record))` does not help, because the cancel takes effect inside `poll`. The twin `BoundedAsyncQueue#tryTakeN` (`Queue.scala:700-705`, one `F.delay`) loses nothing. `Queue.unbounded[IO]` has no override and loses elements too; track Q's `Queue` model has no `tryTakeN`, so its `noLoss` does not cover this. This is an open item in [Queue families model](queue-families-model.md).

Found by `lake exe dqsmoke`: 24 `noLoss` failures in 3 × 6000 random-schedule runs, all in scripts with `tryTake*N`. Lean witness: `bounded(10)`, `tryOffer 1, tryOffer 2, tryTakeN 2`, cancel at once, schedule 5 × `pick 0`, `preempt`, 21 × `pick 0`, `preempt`. The FIFO schedule never shows it: the cancel needs preemption points. Real output (v3.7.1 and series/3.x `de84c01`): 20/20 trials lose elements for each `Dequeue` and `PQueue`, and 0/20 for `Queue.bounded(60000)`. Priority medium. Issue #2920 states the rule for `take`. Record: `bugs/CE-0121.yaml`; reproducer `reproducers/CE-0121/Repro.scala`.

The difftest cannot show CE-0121: it compares by refinement (the real outcome must be in the model set), and its programs never cancel a fiber at a chosen step of `tryTakeN`. The smoke test checks the statements and found the bug.

## Review batch 20 (2026-12-14)

All 15 track D entries FAITHFUL; `queueTwin` low strength. Conditions: CE-0121 `maybe_intended` "possible", priority low, Lean fixed twin (C2); `DqQueueTwinV v` with a kernel refutation of a one-sided variant (C3); `Queue.unbounded` `tryTakeN` in track Q (C6). Review: `review/2026-12-14-review-batch-20.md`.

## Battery (decision 63)

| Structure | Rows | Complete |
|---|---|---|
| Dequeue | 13 operations × {raises, hangs, drops, doubles}; `size` raises/hangs (drops/doubles meaningless: a read); `bounded`, `unbounded` raises/hangs | yes, 58 kernel rows (`DequeueBattery{A,B}.all_checks`) |
| PQueue | 6 operations × 4; `size` raises/hangs; `bounded`, `unbounded` raises/hangs | yes, 30 kernel rows (`DequeueBatteryC.all_checks`) |

Each row: `¬ DqSeqSpecV (vcode i w)` (or `PqSeqSpecV`) from one kernel run of `dqAllScript` / `pqAllScript` (about 17 s, 3 GB each).

## Difftest counts

180,000 generated cases (`opcount.py --max-size 10 --boost tpl_dq=34 tpl_pq=34`; seeds 1 and 2: cases 0–67,499; seed 3: cases 0–44,999), model and harness of commit `31e3366`: 180,000 agree, 0 mismatches, 0 unsupported. Fixed cases `difftest/cases/dequeue.jsonl`: 30/30 agree (CE-0120 case included). Agreeing cases per op (a case counts for each op it uses; `dqNew`/`pqNew` count the cases with that template):

| Op | Seed 1 | Seed 2 | Seed 3 | Total |
|---|---|---|---|---|
| `dqNew` | 59,545 | 59,617 | 39,717 | 158,879 |
| `dqOfferBack` | 23,647 | 23,548 | 15,706 | 62,901 |
| `dqOfferFront` | 23,604 | 23,620 | 15,537 | 62,761 |
| `dqTryOfferBack` | 32,332 | 32,244 | 21,470 | 86,046 |
| `dqTryOfferFront` | 32,047 | 32,046 | 21,378 | 85,471 |
| `dqTakeBack` | 23,685 | 23,586 | 15,693 | 62,964 |
| `dqTakeFront` | 23,537 | 23,724 | 15,446 | 62,707 |
| `dqTryTakeBack` | 31,929 | 32,236 | 21,470 | 85,635 |
| `dqTryTakeFront` | 31,942 | 32,182 | 21,476 | 85,600 |
| `dqReverse` | 24,027 | 23,956 | 15,923 | 63,906 |
| `dqSize` | 24,121 | 24,239 | 16,175 | 64,535 |
| `dqTryOfferBackN` | 29,123 | 29,277 | 19,423 | 77,823 |
| `dqTryOfferFrontN` | 32,092 | 32,107 | 21,435 | 85,634 |
| `dqTryTakeBackN` | 35,649 | 35,714 | 23,742 | 95,105 |
| `dqTryTakeFrontN` | 51,515 | 51,554 | 34,466 | 137,535 |
| `pqNew` | 59,545 | 59,617 | 39,717 | 158,879 |
| `pqOffer` | 36,512 | 36,675 | 24,543 | 97,730 |
| `pqTryOffer` | 48,153 | 48,280 | 32,004 | 128,437 |
| `pqTake` | 36,405 | 36,592 | 24,132 | 97,129 |
| `pqTryTake` | 48,255 | 48,334 | 32,032 | 128,621 |
| `pqSize` | 34,190 | 33,911 | 22,730 | 90,831 |
| `pqTryOfferN` | 42,502 | 42,606 | 28,281 | 113,389 |
| `pqTryTakeN` | 59,545 | 59,617 | 39,717 | 158,879 |

Every op is above 50,000 over three seeds (minimum `dqTakeFront`, 62,707). Generator name bases (`gen.py`): dequeue 120000, pqueue 140000 (moved from 130000 in the merge with track M, which uses 130000 for MapRef). `fresh` does not draw from the RNG, so the move does not change the generated programs. Method notes: [Differential testing](../methodology/differential-testing.md), section "Format v2, track D".

## See Also

- [Queue families model](queue-families-model.md)
- [AtomicCell model](atomiccell-model.md)
- [Differential testing](../methodology/differential-testing.md)
- [Lessons for Cats Effect](../methodology/lessons-for-cats-effect.md)
