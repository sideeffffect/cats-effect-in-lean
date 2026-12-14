# Phase 7 batch 7.4 gate report and Phase 7 gate (2026-12-14, passed 2026-12-14)

> Sources: review batch 20 (2026-12-14): registries, Props, mirrors, witnesses, batteries, CE-0120, CE-0121, CE-0130 and reproducers, inventory, Scala source v3.7.1; CI runs `49255562424` (`039be08`) and `49268801975` (`bf2e4a7`)
> Raw: [Review batch 20 notes](../../raw/project-decisions/2026-12-14-review-batch-20-notes.md); [Phase 7 gate passed, Phase 8 start](../../raw/project-decisions/2026-12-14-phase7-gate-passed.md); [CI apt 403](../../raw/project-decisions/2026-12-14-ci-apt-microsoft-403.md); [Batch 7.3 gate passed, batch 7.4 start](../../raw/project-decisions/2026-12-14-phase7-batch3-gate-passed.md)

## Overview

Phase 7 batch 7.4 ran on 2026-12-14 in tracks D (`Dequeue`, `PQueue`) and M (`MapRef`; first conditions C2–C5 of review batch 19) (decisions 70–71). Full review: `review/2026-12-14-review-batch-20.md`.

**Batch 7.4 gate PASSED (2026-12-14).** Review batch 20: PASS on condition C1, no blockers. C1 is closed: CI run `49268801975` on `bf2e4a7` (contains `039be08`) ended `success`. The two attempts of run `49255562424` failed only in an `apt-get update` setup step (403 from packages.microsoft.com), before any Lean step; `bf2e4a7` fixes that step.

18 of 18 entries are FAITHFUL. The batteries are complete (58, 30 and 86 rows). Conditions C2–C5 of review batch 19 are closed.

**Phase 7 gate PASSED (2026-12-14).** Rule: rows reviewed FAITHFUL. Batches 7.1–7.4 all passed: 78 of 78 Phase 7 entries FAITHFUL; 0 proven, 8 refuted, 70 open.

## Verdict table (batch 7.4)

| # | Entry | Status | Verdict (batch 20) |
|---|---|---|---|
| 1 | `std.Dequeue.seqSpec` | open | FAITHFUL (statement) |
| 2 | `std.Dequeue.tryOfferFrontN.atFront` | refuted (CE-0120) | FAITHFUL |
| 3 | `std.Dequeue.noLoss` | refuted (CE-0121) | FAITHFUL |
| 4 | `std.Dequeue.noLossNoTakeN` | open | FAITHFUL (statement) |
| 5 | `std.Dequeue.noDup` | open | FAITHFUL (statement) |
| 6 | `std.Dequeue.fifo` | open | FAITHFUL (statement) |
| 7 | `std.Dequeue.noDeadlock` | open | FAITHFUL (statement) |
| 8 | `std.Dequeue.takerLiveness` | open | FAITHFUL (statement) |
| 9 | `std.Dequeue.queueTwin` | open | FAITHFUL (statement, low strength; C3) |
| 10 | `std.PQueue.seqSpec` | open | FAITHFUL (statement) |
| 11 | `std.PQueue.noLoss` | refuted (CE-0121) | FAITHFUL |
| 12 | `std.PQueue.noLossNoTakeN` | open | FAITHFUL (statement) |
| 13 | `std.PQueue.noDup` | open | FAITHFUL (statement) |
| 14 | `std.PQueue.noDeadlock` | open | FAITHFUL (statement) |
| 15 | `std.PQueue.takerLiveness` | open | FAITHFUL (statement) |
| 16 | `std.MapRef.seqSpec` | open | FAITHFUL (statement) |
| 17 | `std.MapRef.access.keyIndependent` | refuted (CE-0130) | FAITHFUL; deliberate behaviour with a doc gap (C4) |
| 18 | `std.MapRef.noLostUpdate` | open | FAITHFUL (statement) |

## Findings

- **CE-0121:** a canceled `tryTake*N` on `Dequeue` or `PQueue` loses the elements that it already took. `Queue.unbounded` has the same loop. The reviewer recommends priority low and `maybe_intended: possible` (C2).
- **CE-0120** (low): `Dequeue#tryOfferFrontN` puts only the first element at the front.
- **CE-0130:** the `MapRef` `access` setter of the single-map factories fails after a write to another key. This is deliberate (commit `5d95d65ffa`, PRs #2901, #4116), so it is a doc gap, not a library bug (C4).

## Phase 7 summary

| Batch | Structures | Entries | Refuted (bug) | Gate |
|---|---|---|---|---|
| 7.1 | Queue twins, Semaphore, Mutex, CountDownLatch, CyclicBarrier | 35 | 1 (CE-0060) | [report](phase7-batch1-gate-report.md) |
| 7.2 | Supervisor, Dispatcher | 15 | 2 (CE-0090, CE-0091) | [report](phase7-batch2-gate-report.md) |
| 7.3 | Hotswap, AtomicCell | 10 | 1 (CE-0100) | [report](phase7-batch3-gate-report.md) |
| 7.4 | Dequeue, PQueue, MapRef | 18 | 4 (CE-0120, CE-0121 ×2, CE-0130) | this report |

## Open conditions (not gate items; track F, decision 72)

- **C2:** CE-0121 `maybe_intended` and priority; a Lean fixed twin.
- **C3:** `queueTwin` variant parameter and a one-sided kernel refutation; name the companion.
- **C4:** CE-0130 as kind `doc`; add to [Semantics](../cats-effect/semantics.md); citation `MR:27`.
- **C5:** two MapRef `Invariant` inventory rows to `todo`.
- **C6:** `tryTakeN` for the track Q `Queue` model, or a note that its `noLoss` does not cover it.

## See Also

- [Project plan](project-plan.md)
- [Phase 7 batch 7.3 gate report](phase7-batch3-gate-report.md)
- [Dequeue and PQueue model](../cats-effect/dequeue-pqueue-model.md)
- [MapRef model](../cats-effect/mapref-model.md)
