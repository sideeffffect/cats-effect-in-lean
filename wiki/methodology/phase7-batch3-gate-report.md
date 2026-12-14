# Phase 7 batch 7.3 gate report (2026-12-14, passed 2026-12-14)

> Sources: review batch 19 (2026-12-14): registries, Props, mirrors, witnesses, batteries, CE-0100 and its reproducer, difftest generator changes, inventory, Scala source v3.7.1; CI run `49198772255` on `e9ee862`
> Raw: [Review batch 19 notes](../../raw/project-decisions/2026-12-14-review-batch-19-notes.md); [Gate passed, batch 7.4 start](../../raw/project-decisions/2026-12-14-phase7-batch3-gate-passed.md); [Batch 7.3 start](../../raw/project-decisions/2026-11-30-phase7-batch3-start.md); [Decision 69 closed](../../raw/project-decisions/2026-11-30-decision-69-closed.md)

## Overview

Phase 7 batch 7.3 ran from 2026-11-30 to 2026-12-14 in tracks H (`Hotswap`, `NonEmptyHotswap`) and A (`AtomicCell`) (decision 68). Gate rule ([Project plan](project-plan.md), Phase 7): rows reviewed FAITHFUL; decision 63: each battery complete. Full review: `review/2026-12-14-review-batch-19.md`.

**Gate PASSED (2026-12-14).** Review batch 19: PASS on condition C1, no blockers. C1 is closed: CI run `49198772255` on `e9ee862` ended `success`, including all heavy-proofs jobs. The first attempt failed in 1 of 180 jobs, in the `apt-get` setup step before any Lean step; `gh run rerun --failed` passed.

10 of 10 entries are FAITHFUL. Both batteries are complete and kernel-checked (H: 20 rows, A: 46 rows).

## Verdict table (all batch 7.3 registry entries)

| # | Entry | Status | Verdict (batch 19) |
|---|---|---|---|
| 1 | `std.Hotswap.releaseOnce` | open | FAITHFUL (statement) |
| 2 | `std.Hotswap.noLeak` | open | FAITHFUL (statement) |
| 3 | `std.Hotswap.leaseSafe` | open | FAITHFUL (statement) |
| 4 | `std.Hotswap.swapOrder` | open | FAITHFUL (statement, low strength) |
| 5 | `std.Hotswap.seqSpec` | open | FAITHFUL (statement) |
| 6 | `std.Hotswap.noDeadlock` | refuted (CE-0100) | FAITHFUL |
| 7 | `std.AtomicCell.seqSpec` | open | FAITHFUL (statement) |
| 8 | `std.AtomicCell.evalModify.exclusive` | open | FAITHFUL (statement) |
| 9 | `std.AtomicCell.noLostUpdate` | open | FAITHFUL (statement) |
| 10 | `std.AtomicCell.implTwin` | open | FAITHFUL (statement, low strength; condition C2) |

Proven / refuted / open (registry): 0 / 1 / 9. Counted (FAITHFUL): 0 / 1 / 9.

## Bug found

- **CE-0100** (priority medium): `NonEmptyHotswap.get` takes a permit and then raises "Hotswap already finalized" without giving the permit back. After that, `swap`, `clear` and the release can hang. Reproduced on v3.7.1 and `series/3.x`. Kernel refutation of `std.Hotswap.noDeadlock`; the fixed twin satisfies it.

## Reviewer flags (judged in batch 19)

- The default `tpl_hs` mix dropped the late CE-0100 shape: no violation. The cases agreed; they were removed to keep the unchanged self-test bound. The boosted mix and the golden file keep the shape.
- CE-0100 scenario D (get during the close) has Scala evidence only: not a gate item.
- `std.Hotswap.apply` and `std.Hotswap.create` changed to modelled: justified.

## Open conditions (not gate items; assigned to track M, decision 71)

- **C2:** `implTwin`: name the companion statements; add a one-sided variant with a kernel refutation before any proof of `implTwin`.
- **C3:** CE-0100 record: correct the "the model can express it" text; commit the 0/40 fixed-copy control of scenario D.
- **C4:** add the scenario D shape to `difftest/cases/track_h_hotswap.jsonl`.
- **C5:** fix the priority text in [Hotswap model](../cats-effect/hotswap-model.md); give the reasons for the `swapOrder` hypotheses.

## See Also

- [Project plan](project-plan.md)
- [Phase 7 batch 7.2 gate report](phase7-batch2-gate-report.md)
- [Hotswap model](../cats-effect/hotswap-model.md)
- [AtomicCell model](../cats-effect/atomiccell-model.md)
