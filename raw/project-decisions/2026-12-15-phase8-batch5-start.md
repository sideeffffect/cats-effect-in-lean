# Phase 8 batch 8.4 gate and batch 8.5 start (2026-12-15)

- Review batch 24: batch 8.4 gate PASS on condition C1 (CI green on `6ec2b33`). Phase 8 gate PASS on conditions C1 and C4 (C4 made stricter: paranoid default must pass after the track K fix on a commit that contains `6ec2b33`; paranoid heavy must run on such a commit; heavy run `49405971454` results recorded per kernel).
- Counts (review 24): 2 rows judged, both FAITHFUL (`AtomicCell.seqSpec` proven; `closedNoRun` restated, open). Phase 8 (reviews 21–24): 23 rows, all FAITHFUL: 4 proven, 7 refuted, 12 open. Registry: 116 entries, 7 proven, 19 refuted, 90 open.
- Review 23 C1–C3 are closed (C1: CI `49405966608` on `55fc368` success). Review 23 C4 continues as review 24 C4.

80. Phase 8 batch 8.5 has 2 tracks:
    - **K (CI, already running):** fix the nanoda memory use in `lake check --paranoid` without any gate weakening ([failures](2026-12-15-paranoid-default-failures.md)). The orchestrator then dispatches both paranoid workflows.
    - **P4 (proofs, fourth round):** first the small review 24 items: a Supervisor model variant without the `insertResult` gate (`SV:304-311`) that breaks `closedNoRun` part 1 in the kernel (N2), and the `twinSeq` registry note (N3: needs a progress lemma). Then the two-fiber "start one child, then join it" schedule lemma that the five queue-family `seqSpec` entries need, and as many of those entries as it unlocks (Queue Concurrent, Queue Async, Dequeue, PQueue; `twinSeq` last). Bug ids CE-0150..CE-0159; codec namespaces 155–159.
81. Track P4 does not edit CI workflows, `lakefile` targets or `RegistryHeavy.heavyModules` while track K runs, except to add its own new heavy modules (coordinate by merging `origin/main` before the final checks).
