# Dequeue and PQueue model, CE-0120, CE-0121, CE-0148

> Sources: Cats Effect v3.7.1 (`std/.../Dequeue.scala`, `std/.../PQueue.scala`, `std/.../QueueSink.scala`, `std/.../QueueSource.scala`, `std/.../internal/BankersQueue.scala`, `std/.../internal/BinomialHeap.scala`); own Lean, difftest, kernel and reproducer runs, 2026-12-14
> Raw: [Review batch 34 notes](../../raw/project-decisions/2026-12-16-review-batch-34-notes.md); [Phase 8 track N9 notes](../../raw/project-decisions/2026-12-16-phase8-track-n9-notes.md); [Review batch 33 notes](../../raw/project-decisions/2026-12-16-review-batch-33-notes.md); [Phase 8 track N8 notes](../../raw/project-decisions/2026-12-16-phase8-track-n8-notes.md); [Track D notes](../../raw/cats-effect/2026-12-14-track-d-dequeue-pqueue-notes.md); [Track D notes 2: CE-0121, smoke, run limits](../../raw/cats-effect/2026-12-14-track-d-ce0121-notes.md); [Track D notes 3: Queue gap, merge with track M](../../raw/cats-effect/2026-12-14-track-d-queue-trytaken-gap.md); [Review batch 20 notes](../../raw/project-decisions/2026-12-14-review-batch-20-notes.md); [C2-C6 notes](../../raw/project-decisions/2026-12-14-review-batch-20-conditions-c2-c6-notes.md)

## Overview

Phase 7, batch 7.4, track D. Mirrors of `std.Dequeue` (`BoundedDequeue` on `BankersQueue`; `unbounded` = `bounded(Int.MaxValue)`) and `std.PQueue` (`PQueueImpl` on `BinomialHeap`) with `F = IO`, every public method (both ends, `reverse`, `size`, the batch methods `tryOffer*N`, `tryTake*N`). Difftest ops `dq*`, `pq*` (format v2). 15 registered statements: 12 `open` with kernel-checked satisfying runs and wrong functions, 3 `refuted` (CE-0120; CE-0121 twice). The decision 63 battery is complete (88 rows). Codec namespaces 120 (Dequeue), 122 (PQueue), 124 (harness).

## Files

| File | Content |
|---|---|
| `CatsEffectInLean/Std/Dequeue.lean` | Mirror (`DL` closures, `opIO`, `newIO`); variants `vcode i w`, the fixed twins `vFixed = 50` (CE-0120) and `vFixedTakeN = 70` (CE-0121) |
| `CatsEffectInLean/Std/DequeueFixedZero.lean` | Fixed twin of CE-0148 (variant 71, `fixEnv`): `_take` with the `Queue.scala:441` check; `Std/Dequeue.lean` unchanged |
| `Proofs/Phase8/DequeueZeroFifoFixed.lean` | `fixed4_run`, `fixed5_run` (lean_lib `HeavyProofs`) |
| `CatsEffectInLean/Std/PQueue.lean` | Mirror (`PL` closures, binomial heap as `Val` trees); variants; `natLe` |
| `CatsEffectInLean/Props/Phase7/Dequeue.lean` | Harness (one for Dequeue, PQueue and the track Q twin), the 13 statements |
| `CatsEffectInLean/Proofs/Phase7/DequeueFrontN.lean` | `dqAtFront_refuted` (CE-0120, default build) |
| `Proofs/Phase7/DequeueTakeN.lean` | `dqNoLoss_refuted`, `pqNoLoss_refuted` (CE-0121, default build) |
| `Proofs/Phase7/DequeueFrontNFixed.lean`, `DequeueTakeNFixed.lean` | Fixed-twin checks of CE-0120 and CE-0121 (lean_lib `TwinChecks`) |
| `Proofs/Phase7/DequeueTwin.lean`, `DequeueTwinCert.lean` | `twin_oneSided`: certificate refutation of a one-sided `queueTwin` variant (lean_lib `HeavyProofs`) |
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
| 3 | `std.Dequeue.noLoss` | **refuted** (CE-0121) | `dqNoLoss_refuted` (`DequeueTakeN`); fixed twin `DequeueTakeNFixed.all_checks` |
| 3b | `std.Dequeue.noLossNoTakeN` | open | `dqNoLoss_sat`; `takeFront` doubles |
| 4 | `std.Dequeue.noDup` | open | `dqNoDup_sat`; `offerBack` doubles |
| 5 | `std.Dequeue.fifo` | open | `dqFifo_sat`; `offerBack` doubles |
| 6 | `std.Dequeue.noDeadlock` | open | `dqNoDeadlock_sat`; `bounded` hangs |
| 7 | `std.Dequeue.takerLiveness` | open | `dqLive_sat`; `offerBack` drops |
| 8 | `std.Dequeue.queueTwin` | open | `dqTwin_sat`; `takeFront` drops differs; `twin_oneSided` (`DqQueueTwinV (vcode 2 2)` false, kernel certificate); companion `seqSpec` |
| 9 | `std.PQueue.seqSpec` | open | `pqSeq_sat`; battery C (30 rows) |
| 10 | `std.PQueue.noLoss` | **refuted** (CE-0121) | `pqNoLoss_refuted` (`DequeueTakeN`); fixed twin `DequeueTakeNFixed.all_checks` |
| 14 | `std.Queue.noLossTakeN` (track Q mirror) | **refuted** (CE-0121) | `qNoLossTakeN_refuted` (`DequeueTakeN`, `Queue.unbounded`) |
| 10b | `std.PQueue.noLossNoTakeN` | open | `pqNoLoss_sat`; `take` doubles |
| 11 | `std.PQueue.noDup` | open | `pqNoDup_sat`; `offer` doubles |
| 12 | `std.PQueue.noDeadlock` | open | `pqNoDeadlock_sat`; `bounded` hangs |
| 13 | `std.PQueue.takerLiveness` | open | `pqLive_sat`; `offer` drops |

Statements 3–7, 3b and 10–13, 10b quantify over all scripts, cancel plans, capacities and `PChoice` schedules; the PQueue ones also over every order `le` (no order law needed).

## Phase 8 proof work (track Q11)

`std.Dequeue.seqSpec` and `std.Dequeue.queueTwin` use the one-child harness shape of the Queue `seqSpec` rows. Track Q11 (batch 8.16) made the coupling core generic in the harness and gave the Dequeue instance `DequeueHI.dHI` (environment `henv natLe`, profile `dequeueProfile`) and the root starts of `dq`, `dqU` and the twin queues. The harness closures differ from the Queue harness only in tags (`DH.joinRec` 5, `cancelNext` 6, `drainK` 7); the program shapes of join, cancel and drain are the same. Still open: child op chains (Queue ops via `opProg` in this harness, Dequeue ops with the `BankersQueue` codec), a generic child builder, the `dqSpecRun` bridge and progress. Plan and estimates: [phase 8 proofs, track Q11](../methodology/phase8-proofs.md#track-q11-the-one-child-coupling-core-generic-in-the-harness-batch-816).

## CE-0120

`Dequeue#tryOfferFrontN(list)` puts only the first element at the front; the rest go to the back. The recursion of `_tryOfferN` (D:497) calls `tryOfferN(t)` = `QueueSink.tryOfferN(t, tryOffer)`, and `tryOffer` = `tryOfferBack`. Real output: after `offerBack(0)`, `tryOfferFrontN(List(1, 2, 3))` drains `1, 0, 2, 3` (v3.7.1 and series/3.x `de84c01`). Priority low (a convenience method, no race). Record: `bugs/CE-0120.yaml`; reproducer `reproducers/CE-0120/Repro.scala`.

## CE-0121

A canceled `tryTake*N` loses elements. `Dequeue#_tryTakeN` (D:359-377) and the default `QueueSource.tryTakeN` (`QueueSource.scala:61-77`, used by `PQueue`) loop over `tryTake` with no mask. A cancel between two steps drops the accumulator: the elements are out of the queue and nobody has them. The atomic test pattern `uncancelable(poll => poll(op).map(record))` does not help, because the cancel takes effect inside `poll`. The twin `BoundedAsyncQueue#tryTakeN` (`Queue.scala:700-705`, one `F.delay`) loses nothing. `Queue.unbounded[IO]` and `BoundedQueue` (`Queue.bounded(n)` for n = 1 or n ≥ 65534) have no override and lose elements too. Since review batch 20 (C6) the track Q model mirrors `tryTakeN`, and `std.Queue.noLossTakeN` is refuted (see [Queue families model](queue-families-model.md#trytaken-review-batch-20-c6)).

Found by `lake exe dqsmoke`: 24 `noLoss` failures in 3 × 6000 random-schedule runs, all in scripts with `tryTake*N`. Lean witness: `bounded(10)`, `tryOffer 1, tryOffer 2, tryTakeN 2`, cancel at once, schedule 5 × `pick 0`, `preempt`, 21 × `pick 0`, `preempt`. The FIFO schedule never shows it: the cancel needs preemption points. Real output (v3.7.1 and series/3.x `de84c01`): 20/20 trials lose elements for each `Dequeue` and `PQueue`, 19/20 or 20/20 for `Queue.unbounded`, 20/20 for `Queue.bounded(70000)`, and 0/20 for `Queue.bounded(60000)`. Priority low (review batch 20, C2; was medium). `maybe_intended`: possible. Against a bug: the default has only `Monad[F]` (`QueueSource.scala:53`); the Scaladoc says "simply recursively calling tryTake" (`QueueSource.scala:42-45`); a caller can mask the whole non-blocking call. Issue #2920 states the rule for `take`. Record: `bugs/CE-0121.yaml`; reproducer `reproducers/CE-0121/Repro.scala`.

The difftest cannot show CE-0121: it compares by refinement (the real outcome must be in the model set), and its programs never cancel a fiber at a chosen step of `tryTakeN`. The smoke test checks the statements and found the bug.

## CE-0148

`Dequeue.bounded(0)` does not keep the order of waiting offerers. Commit `78138221d1` (PR #3194, "resolve fifo issues") made `Queue.bounded(0)` a `Queue.synchronous` and added the test "respect fifo order with zero capacity" to the bounded `Queue` tests (`QueueSuite.scala:155-167`). `Dequeue` and `PQueue` kept the old logic, and `DequeueSuite` has no such test. In `BoundedDequeue._take` (D:208-212) a taker that finds an element and waiting offerers releases the next offerer; with capacity 0 that offerer finds no taker and no room (D:163) and goes to the END of the offerer queue (D:180). Real output, CE test with 5 offerers: TestControl 20/20 runs not FIFO (for example `[0, 1, 3, 2, 4]`), `Queue.bounded(0)` 0/20; the same on series/3.x and series/3.7.x.

Lean: `Props/Phase8/DequeueZeroFifo.lean` (namespace 164; the CE test as a harness over the track D targets, `ZeroFifoT t`, registered `dqZeroFifo`), `Proofs/Phase8/DequeueZeroFifo.lean` (heavy, 31 s): `dqZeroFifo_refuted` (k = 4: `[0, 1, 3, 2]`), twin runs `qSync_run`, `qBounded0_run` (k = 5: `[0, 1, 2, 3, 4]`), `dqZero3_run` (k = 3 keeps the order). Registry: `std.Dequeue.zeroCapacityFifo` (RegistryHeavy). Priority low; `maybe_intended`: possible, because `Queue.bounded(1)` and `Dequeue.bounded(1)` also reorder waiting offerers and no CE test covers capacity 1. `PQueue.bounded(0)` has the same code shape but promises priority order, so it is not in the statement. Record: `bugs/CE-0148.yaml`; reproducer `reproducers/CE-0148/Repro.scala`.

Not filed (track N8): with capacity 0, `tryTake` gives `None` while an offerer waits (`Queue.bounded(0)` gives `Some`); `size` can be above the capacity right after offers to woken takers (also `Queue.bounded(1)`); a taker canceled during the exchange leaves the element in the queue (not lost).

Review batch 33 ([review](../../review/2026-12-16-review-batch-33.md)): `std.Dequeue.zeroCapacityFifo` FAITHFUL (refuted, CE-0148). `DequeueSuite.scala:73-154` has three zero-capacity tests, none on the order of waiting offerers. Notes (N3): add k = 4 to the reproducer or a kernel run for k = 5; `ordinary_inputs` (k = 3 keeps the order) is one run on one schedule; a fixed `Dequeue` variant with the `size - 1 < capacity` check (`Queue.scala:441`) would show the cause in the model. The 5 named rows stay `todo` (allowed, as for CE-0121).

Track N9 (batch 8.14, review 33 N3; [notes](../../raw/project-decisions/2026-12-16-phase8-track-n9-notes.md)): the reproducer now runs k = 4 and k = 5, 20 TestControl and 20 default-runtime runs each, and k = 2, 3 as information. Runs not FIFO on v3.7.1: k = 2 0/20 and 0/20, **k = 3 11/20 and 6/20**, k = 4 16/20 and 19/20, k = 5 19/20 and 20/20 (series/3.x similar; `Queue.bounded(0)` 0/20 everywhere). So the real library loses the order from 3 waiting offerers on; `dqZero3_run` is only the model's default schedule. Fixed twin: variant 71 (`Std/DequeueFixedZero.lean`) releases the next offerer only if `size - 1 < capacity`; `fixed4_run` and `fixed5_run` (kernel, default schedule) give `[0, 1, 2, 3]` and `[0, 1, 2, 3, 4]`. This shows the cause named in the record.

Review batch 34 ([review](../../review/2026-12-16-review-batch-34.md)): variant 71 changes only the `Dequeue.scala:208-212` case of `takeMod` (the `Queue.scala:441` check; else branch as `Queue.scala:445`); `tryTakeMod` stays, as `Queue#tryTake` (`Queue.scala:484-496`) has no check either. Review 33 N3 closed; `std.Dequeue.zeroCapacityFifo` stays FAITHFUL.

## Review batch 20 (2026-12-14)

All 15 track D entries FAITHFUL; `queueTwin` low strength. Conditions: CE-0121 `maybe_intended` "possible", priority low, Lean fixed twin (C2); `DqQueueTwinV v` with a kernel refutation of a one-sided variant (C3); `Queue.unbounded` `tryTakeN` in track Q (C6). Review: `review/2026-12-14-review-batch-20.md`.

Closed by track F (2026-12-14, [C2-C6 notes](../../raw/project-decisions/2026-12-14-review-batch-20-conditions-c2-c6-notes.md)):

- C2: fixed twin `vFixedTakeN = 70` runs the loop in `uncancelable(_ => …)`. `DequeueTakeNFixed.all_checks`: on the refuting input and 11 schedules, variant 70 meets `noLoss` for Dequeue and PQueue, variant 0 fails (kernel, 17 s, 1.3 GB).
- C3: `DqQueueTwinV v`. Variant `vcode 2 2` (`tryOfferBack` drops) on `[tryOffer 1]`, `bounded(1)`: the queue side ends `Succeeded(())` with a run that no dequeue run gives. The negation needs every dequeue run, so a CertP certificate of 1,085 states (5 chunks of 220; 76 s, 3.6 GB, `HeavyProofs`). Other candidates: `size` raises 943 states, `takeFront` drops 2,995.
- C6: see [Queue families model](queue-families-model.md#trytaken-review-batch-20-c6).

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
- [Phase 8 search](../methodology/phase8-search.md) (track N8: CE-0148; track N9: k = 4, fixed twin)
