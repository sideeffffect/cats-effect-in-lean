# Phase 8 batch 8.5 gate and batch 8.6 start (2026-12-15)

- Review batch 25: batch 8.5 gate PASS on condition C1 (CI green on `79177cd` or a later docs-only commit). Phase 8 gate PASS on conditions C1, C2, C3 (C2: per-kernel results of paranoid runs `49405971454`, `49453184339`, `49453187738` recorded in `raw/`; C3: one heavy paranoid run on a commit that contains `79177cd`; the weekly run is enough).
- Review 24 C1 closed (CI `49443065732` on `6ec2b33` success). Track K fix judged not a gate weakening.
- Counts: 116 entries, 7 proven, 19 refuted, 90 open. Phase 8: 23 rows judged, all FAITHFUL.
- Review 25 N2: `Queue.unbounded` for a `Concurrent` that is not `Async` is a bounded queue of capacity `Int.MaxValue` (`Queue.scala:101-103`), against the Scaladoc "offer never blocks semantically" (`Queue.scala:151-153`). Low-priority candidate; no bug record yet.

82. Phase 8 batch 8.6 has 2 tracks:
    - **Q (queue proofs):** the two-fiber start-then-join `Spec` instance for `MultiFiber.outcomes_of_spec` (frame for shared heap fields and the join callback; `sym_run` support for two-fiber states), then `std.Queue.Concurrent.seqSpec` and the other queue-family rows as far as it gets; then a progress lemma and the `twinSeq` unbounded-pair question (refute for that pair if false; register a variant for scripts with fewer than `Int.MaxValue` offers). Bug ids CE-0150..CE-0159; codec namespaces 155–159.
    - **N (new properties):** Phase 8 step 1 for modelled areas: collect promised behaviours that have no registry entry yet (twins first, then undisputed invariants, then Scaladoc sentences in context), smoke-test each against the model and the real library, register the ones that survive, and search them with the repaired smoke tools. Each hit: refutation, bug record, reproducer, duplicate search. Bug ids CE-0142..CE-0149 (still unused); codec namespaces 150–154.
83. Track N does not edit queue-family registry rows or the MultiFiber/SingleFiber/SymRun modules (track Q owns them). New modules that import `Lean` or the tactic modules must be heavy modules without `partial` constants (track K rule).
