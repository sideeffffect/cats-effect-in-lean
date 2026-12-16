# Phase 8 batch 8.16 gate and batch 8.17 start (decisions 105–106)

Date: 2026-12-16. Source: review/2026-12-16-review-batch-36.md (head c217298), CI job logs, orchestrator decision.

## Batch 8.16 gate

Review batch 36: the Q11 refactor keeps every registered theorem type (`concSeqSpec_proven`, `asyncSeqSpec_proven`, `twinSeqOrdinary_proven`, `twinSeqFinite_proven`, `twinSeq_false_model`); the Queue rows stay FAITHFUL; `core.IO.guaranteeCase.finalizerErrorKeepsPrimary` (now a conjunction with a bracketCase part, CE-0160) FAITHFUL. Audit: 133 entries, 11 proven, 29 refuted, 93 open (no change). No blockers. Gate PASS on conditions:
- C1: CI green on a commit that contains `dffe0ba`, including the job "Heavy proofs audit (roots, audit_heavy, axioms)". If C1 is not met at the batch 8.17 gate, the rows that depend on it become HOLLOW and that gate fails (review 36). Replaces review 35 C1.
- C2: one `paranoid.yml` and one sharded `paranoid-heavy.yml` run on a commit that contains `dffe0ba`; only the three kernel jobs of `QUESTIONS.md` Q7 may be red. Replaces review 35 C2.

CI facts at the gate (orchestrator, run 49752443708 on `dfeefc7`, job 153310266420): every job passed except "Heavy proofs audit", which was cancelled at its 90-minute limit (started 09:34, `audit_heavy` built at 09:42, no output until the cancel at 11:05). Every "Heavy module" matrix job was green. The last green heavy audit is on `3ad2cc1` (76 of 90 minutes, review 36 N3). Track T2 (started 2026-12-16, branch `fix/heavy-audit-time-t2`) finds the slow step and fixes it without dropping a module, root or axiom check; its CI change gets an independent review before merge (decisions 90–104). Raising `timeout-minutes` alone is not allowed (only the user may relax a gate bound).

Review 36 notes, handled here (raw notes and old reviews are not edited):
- N1, N4, N6: given to track N12 (below).
- N2, N3: taken into decision 105.
- N5, N7, N8: information only.

## Decision 105: batch 8.17 = tracks Q12 and N12

- Track Q12 (proof, second part of the Dequeue job; Q11 plan): make the child builder (`mkChildI`) and the progress proof (`QueueProgPos`, `QueueProg`) generic in the harness. Order the later tracks so that `std.Dequeue.seqSpec` comes before `std.Dequeue.queueTwin` (review 36 N2: with one fiber, `queueTwin` cannot show the known code difference). CI budget (review 36 N3): Q12 may add or change heavy modules, but the orchestrator merges Q12 only after T2 is merged and a CI heavy audit fits its limit; Q12 records the local build time of each new or changed heavy module. Bug ids CE-0150..CE-0159, codec namespaces 155–159.
- Track N12 (search, twelfth round):
  1. Review 36 N1: correct the CE-0160 Resource claims. `Resource.make` calls `release(a)` early (`Resource.scala:900-902`, `:826-831`), so reproducer case E shows that early call, and an `onFinalizeCase` function that always throws fails at the early `Outcome.canceled` call (`IO.scala:525`). Record the output of the `makeCase` probe with a release that throws only for `Errored` (probe T4a), which is the CE-0160 path; fix the record and the reproducer cases E and F.
  2. Review 36 N4: put `bracketCaseKeepsPrimary_refuted` under the axiom check (as the other refutation theorems are).
  3. Review 36 N6: correct the CE-0144 text: `asLocal` exists since 3.6.0; only `asLocal[F]` is new in 3.7.0.
  4. New candidates in modelled areas with the fewest earlier search rounds; prefer findings that need no new heavy module until T2 is merged.
  Bug ids CE-0161..CE-0164; codec namespaces 167–174 (check for collisions first).

No track for `QUESTIONS.md` Q7 until the user answers it.

## Decision 106: process

Rules from decisions 90 to 104 stay. Review batch 37 reviews Q12 and N12 when both are merged. While the heavy audit job does not fit its limit, a track that adds heavy modules is merged only after T2.
