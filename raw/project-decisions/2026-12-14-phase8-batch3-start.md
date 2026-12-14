# Phase 8 batch 8.2 gate and batch 8.3 start (2026-12-14)

- Review batch 22 gave: batch 8.2 gate PASS on condition C1 (CI green on `b0f9695`); Phase 8 gate PASS on conditions C1–C3.
- Counts (review 22): 13/13 FAITHFUL in this batch; Phase 8 (reviews 21–22): 20/20 FAITHFUL, 1 proven, 7 refuted, 12 open. Registry: 116 entries, 4 proven, 19 refuted, 93 open.
- Review 21 conditions C2–C5 are closed (track G).
- New finding of review 22: the random generators of the smoke tools are weaker than the wiki said (preemption every fourth step in 7 tools; `bracketsmoke` never draws 3 of 6 acquire programs for `bracket`). No verdict changes.
- C1 can also close with a green CI run on a later commit that contains `b0f9695` and changes only docs (same rule as for batch 7.4: `bf2e4a7` contained `039be08`).

76. Phase 8 batch 8.3 has 2 tracks:
    - **R (search repair):** conditions C2–C3 of review batch 22. Fix the input draw of `bracketsmoke` and the preemption draw (`sched`) of the 7 affected tools. Each fix must show the new draw reaches every pattern and every acquire program. Rerun each tool once with a new seed and record the results. Then a wider schedule search where cheap. Bug ids CE-0142..CE-0149 (unused by track G); codec namespaces 150–154.
    - **P2 (proofs, second round):** rank 2 and later of `wiki/methodology/phase8-proofs.md` (`Mutex.lock.seqSpec`: a single-fiber schedule lemma and a per-op invariant over a `WaitingCell` table of any length; then `Semaphore.seqSpec`). Exact registered statements only. Bug ids CE-0150..CE-0159; codec namespaces 155–159.
77. Track P2 does not edit the smoke tools that track R owns. The Phase 8 gate is recorded when C1–C3 of review 22 are closed. Phase 8 work continues after the gate (Phase 9 needs a user decision).
