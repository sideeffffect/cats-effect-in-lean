# Phase 7 batch 7.3 start (2026-11-30)

Source: user answer on 2026-11-30 ("2 tracks now") after the batch 7.2 gate passed.

68. Batch 7.3 starts with 2 tracks (token budget), in parallel worktrees:
    - **H (Hotswap):** `std/Hotswap.scala` and `std/NonEmptyHotswap.scala` (twins where they differ). Codec namespaces 100–109, bug ids CE-0100+.
    - **A (AtomicCell):** `std/AtomicCell.scala` (the `Mutex`-based and the `Async` implementations as twins). Codec namespaces 110–119, bug ids CE-0110+.
    `Dequeue`, `PQueue`, `MapRef` wait for a later batch. Decisions 58, 60–63, 65, 67 apply from the start. Each track checks first that namespaces ≥ 100 work in the codec and in the error-code scheme (`code = ns * 100000 + k`); if not, it records the limit and uses a free range below 100.
69. CI defects found on 2026-11-30, from batch 7.2 (assigned to track P7D):
    - The weekly "Paranoid kernel check" run `46262731904` (1f1e842) failed in "Export every heavy module": 74 expected heavy constants are missing from the export (all from `Proofs/Phase7/DispatcherCommon` and `DispatcherBattery`: `_simp_*`, `match_*.eq_*`, `splitter`, `_sunfold`).
    - The "Lean build and proof checks" job took 49–55 min on the last 4 green pushes, against `timeout-minutes: 60`; on `1f1e842` (wiki-only change) it hit the limit and was cancelled. The fix must keep every check (no check is removed or skipped).
