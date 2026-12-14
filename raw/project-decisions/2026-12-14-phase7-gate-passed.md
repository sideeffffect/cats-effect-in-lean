# Phase 7 batch 7.4 gate and Phase 7 gate passed; Phase 8 start (2026-12-14)

- Review batch 20 gave PASS on condition C1 (CI green on `039be08`, including heavy-proofs).
- CI run `49255562424` on `039be08`: attempts 1 and 2 failed only in job "Heavy module (R15)", step "Allow bwrap user namespaces" (`apt-get update`: 403 from packages.microsoft.com; [note](2026-12-14-ci-apt-microsoft-403.md)). No Lean step failed.
- Fix `bf2e4a7` (contains `039be08`): CI run `49268801975` ended `success`, all jobs. C1 closed.
- Batch 7.4 gate PASSED: 18/18 FAITHFUL (Dequeue 9, PQueue 6, MapRef 3); 4 refuted (CE-0120, CE-0121 ×2, CE-0130), 14 open. Conditions C2–C6 of review batch 20 run in track F (started 2026-12-14 before the gate, follow-ups only).
- Phase 7 gate (rule: rows reviewed FAITHFUL): batches 7.1–7.4 all passed. 78 of 78 Phase 7 registry entries FAITHFUL: 0 proven, 8 refuted, 70 open.
- Phase 8 runs without a user gate (AGENTS.md). The user said on 2026-12-14: keep the work running until "pause".

72. Phase 8 batch 8.1 has 2 tracks:
    - **F (follow-ups):** conditions C2–C6 of review batch 20 (already running).
    - **E (enumerator search):** for every `open` registry entry, run the cheap counterexample search first (the bounded schedule enumerator and the `*Smoke` tools, at larger bounds and more seeds than the tracks used). Then the three Phase 8 candidates from Phase 0: escaped `poll` in a finalizer (decision 11), masked-end `Succeeded` (decision 19), `racePair` loser report twin (decision 25). Each hit: refutation theorem, bug record, reproducer on v3.7.1 and `series/3.x`, duplicate search. Each entry with no hit: record the searched bounds in the registry note. Bug ids CE-0140+; the pqueue generator name base is 140000 (as for namespace 140), so new codec namespaces start at 150 (150–159).
73. When track F ends, the next Phase 8 track is chosen from track E's results (proofs of the strongest open entries, or a second search area).
