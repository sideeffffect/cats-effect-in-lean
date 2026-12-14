# Review batch 20: conditions C2-C6 closed (track F, 2026-12-14)

Source: own work, track F (branch `feat/close-batch-20-c2-c6`, base `77a1602`). Review: `review/2026-12-14-review-batch-20.md`.

## C2: CE-0121 record and fixed twin

- `bugs/CE-0121.yaml`: `priority: low` (was medium). `maybe_intended`: "possible". Reasons against a bug: the signature `tryTakeN(maxN: Option[Int])(implicit F: Monad[F])` (`QueueSource.scala:53`) has only `Monad`, so the default cannot mask; the Scaladoc (`QueueSource.scala:42-45`) says the default is "simply recursively calling tryTake"; a caller can mask the whole non-blocking call. Reason for a bug: #2920 states the rule for `take`, and `BoundedAsyncQueue#tryTakeN` is atomic.
- `likelihood` rewritten: extra loss only when the caller runs `tryTakeN` inside `poll`. fs2 `Stream.fromQueueUnterminated` calls `tryTakeN` with no mask (read with `gh api`, 2026-12-14; not run).
- Lean fixed twin: variant `vFixedTakeN = 70` in `Std/Dequeue.lean` and `Std/PQueue.lean`. `opIO` runs `.uncancelable (fixedTakeNBody o …).fn` for `tryTakeN`; the body is the same `tryTakeNIO` loop. Closure tag 32 in `DL` and `PL`.
- `Proofs/Phase7/DequeueTakeNFixed.lean` (lean_lib `TwinChecks`): on the refuting input, 11 schedules (`[]`, `takeNCs`, two preemptions at a in {5, 6, 7}, b in {21, 24, 27}). Variant 70 meets the claim for Dequeue and PQueue; variant 0 fails it. `all_checks`: 17 s, 1.3 GB.
- `#eval` scan (not kernel): variant 0 loses for a in {5, 6, 7}, b in {21..27}; variant 70 never loses for a < 12, b < 40.

## C3: queueTwin variant parameter

- `DqQueueTwinV v` (`SameResultsV v`), `dqQueueTwin = DqQueueTwinV 0`.
- One-sided variant: `vcode 2 2` (`tryOfferBack` drops; the queue side has no Dequeue variant code). Script `[tryOffer false 1]`, root `.join [0]`, `Dequeue.bounded(1)` vs `Queue.boundedConc(1)`.
- The negation needs every run of the dequeue side, so a CertP certificate (decision 39 / AtomicCell twin pattern). Candidate state counts (dq side / q side): size raises 943 / 1085; tryOffer drops 1085 / 1581; takeFront drops 2995 / 3569. Chosen: tryOffer drops, certificate of the dq side, 1,085 states in 5 chunks of 220.
- `Proofs/Phase7/DequeueTwin.lean` (HeavyProofs): `cert_exact`, `twin_check`, `twin_oneSided : ¬ DqQueueTwinV twinV`. Standalone build 76 s, 3.6 GB. Generator `tools/CertGen/DequeueTwin.lean`.
- Companion: `std.Dequeue.seqSpec` (`dqSeqSpec`, battery of 58 rows) covers the per-operation answers that the weak twin statement does not.

## C4: CE-0130 kind doc

- `kind: doc`; the title and status say deliberate behaviour, documentation gap, not a library bug. Evidence: PR #2901, commit `5d95d65ffa`, PR #4116. Citation `MapRef.scala:28` → `:27`. Refutation theorem kept.

## C5: MapRef Invariant rows

- `std.MapRef.mapRefInvariant`, `std.MapRef.MapRefInvariant.imap`: `todo`.

## C6: tryTakeN in the track Q Queue model

- `Std/QueueFactory.lean`: closure namespace 56 (`QF.takeNK`), `takeNLoopIO` (mirror of `QueueSource.tryTakeN`, `QueueSource.scala:61-77`), `tryTakeNIO` dispatches: `AbstractQueue`, `Synchronous`, `UnboundedAsyncQueue` → loop; `BaseBoundedAsyncQueue` → `QueueAsync.bTryTakeNIO` (one `delay`, `Queue.scala:700-737`: drain up to n, then notify up to n + 1 offerers).
- Statement 14 `qNoLossTakeN` (`Props/Phase7/Dequeue.lean`): kinds boundedConc, unboundedConc, synchronous, bounded (1 < cap < asyncLimit), unbounded; ops = Queue ops plus `tryTakeN false n`. Entry `std.Queue.noLossTakeN`, refuted by `qNoLossTakeN_refuted` (`Queue.unbounded`, schedule `takeNCsQ` = 4 × pick 0, preempt, 16 × pick 0, preempt).
- `#eval` scan: `unbounded` loses at a in {4, 5, 6}, b in {16, 17}; `unboundedConc` at a in {5, 6, 7}, b in {21..27}.
- Difftest op `qTryTakeN {q, n}` (n = 0 means `None`). Smoke: seed 1, 400 cases, 400 agree (qTryTakeN in 323).
- Reproducer: `Queue.unbounded` joins the verdict; `Queue.bounded(70000)` (BoundedQueue) printed. v3.7.1: Dequeue/PQueue 20/20 each, `Queue.bounded(60000)` 0/20, `Queue.unbounded` 19/20, `Queue.bounded(70000)` 20/20, REPRODUCED. series/3.x `3.7.1-89-de84c01`: the same, `Queue.unbounded` 20/20, REPRODUCED.
