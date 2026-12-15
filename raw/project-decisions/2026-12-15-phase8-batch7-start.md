# Phase 8 batch 8.6 gate and batch 8.7 start (2026-12-15)

- Review batch 26: batch 8.6 gate PASS on condition C1 (CI green on `221ce4d` or a later docs-only commit; this also closes review 25 C1). Phase 8 gate PASS on conditions C1–C3 (C2: per-kernel results of paranoid runs `49405971454` and `49453187738`; default run `49453184339` succeeded; C3: one `paranoid.yml` and one `paranoid-heavy.yml` run on a commit that contains `221ce4d`; the weekly runs are enough).
- Counts: 118 entries, 7 proven, 20 refuted, 91 open. Phase 8 (reviews 21–26): 25 rows, all FAITHFUL.
- CE-0142 (`parTraverseN` error path does not wait for canceled workers' finalizers) is refuted and reproduced. It is known upstream (open PR #4736).
- Process breaches in batch 8.6 (each once, self-reported): a `pkill -f` (track N) and a Lean process at 33 GB (track Q).

84. Phase 8 batch 8.7 has 2 tracks:
    - **Q2 (queue proofs, continued):** add the abstract queue-object decoder (`decQ`, with `famOf`) to the symbolic run, with a proof that the real decoder meets its hypothesis; rerun the free-capacity `offer` probe; then the `Spec` instance and `std.Queue.Concurrent.seqSpec` (Async next). Commit the child-side probe as a theorem (review 26 found it in scratch files only). Bug ids CE-0150..CE-0159; codec namespaces 155–159.
    - **N2 (new properties, second round):** same method as track N, in modelled areas that track N did not cover (for example `Ref`, `Deferred`, `Resource` combinators, `Supervisor`/`Dispatcher` Scaladoc sentences, `IO` vs `SyncIO` twins). Bug ids CE-0143..CE-0149; codec namespaces 150–154.
85. Hard memory limit for every heavy local process (Lean, kernels, symbolic runs): run it under `systemd-run --user --scope -p MemoryMax=20G` (or an equivalent hard cap), so a runaway run stops at 20 GB. Stop processes only by PID; never `pkill -f`.
