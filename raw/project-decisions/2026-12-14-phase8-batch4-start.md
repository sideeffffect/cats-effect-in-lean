# Phase 8 batch 8.3 gate and batch 8.4 start (2026-12-14)

- Review batch 23: batch 8.3 gate PASS on condition C1 (CI green on `b559317` or a later docs-only commit). Phase 8 gate PASS on conditions C1–C4.
- Counts (review 23): 5 rows judged, 4 FAITHFUL, 1 HOLLOW (`std.Supervisor.closedNoRun`: the registered property counts per child index, so a restart that runs `fa` again gives a model counterexample that is not a library bug). Phase 8 (reviews 21–23): 22 rows, 21 FAITHFUL (3 proven, 7 refuted, 11 open), 1 HOLLOW. Audit: 116 entries, 6 proven, 19 refuted, 91 open.
- Review 22 C2–C3 are closed by track R.
- C4 (paranoid workflows on a commit that contains `b559317`): the orchestrator starts `paranoid.yml` and `paranoid-heavy.yml` by `workflow_dispatch` after this commit is pushed, and records the results.

78. Phase 8 batch 8.4 has 2 tracks:
    - **S (conditions):** review 23 C2 (restate `closedNoRun` part 1 with one key per `supervise` call; keep both restart values and all schedules; no refutation, no bug record; kernel `v9` break, a witness, `supsmoke 6000 11000000 v0` with 0 violations) and C3 (`dispsmoke` high-bit draws, printed coverage check, rerun 1000 runs with a new base). Then the `hssmoke` input-draw check (review 23 note). Bug ids CE-0142..CE-0149; codec namespaces 150–154.
    - **P3 (proofs, third round):** the other `seqSpec` entries (AtomicCell, Queue, Dequeue, PQueue, `twinSeq`) with the reusable lemmas of track P2 (`SingleFiber.outcomes_of_good`, `sym_run`, `SeqEnv`). Exact registered statements; real-library check for each proven statement. Bug ids CE-0150..CE-0159; codec namespaces 155–159.
79. Track P3 does not edit the Supervisor and Dispatcher rows or the smoke tools (track S owns them). The Phase 8 gate is recorded when review 23 C1–C4 are closed and the next review judges the restated `closedNoRun` row.
