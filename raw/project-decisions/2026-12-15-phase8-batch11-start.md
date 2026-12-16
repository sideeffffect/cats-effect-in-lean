# Phase 8 batch 8.10 gate and batch 8.11 start (decisions 93–94)

Date: 2026-12-15. Source: review/2026-12-15-review-batch-30.md (head 8cac52c), CI run list, orchestrator decision.

## Batch 8.10 gate

Review batch 30: `kernel.Resource.allocated.releaseOnError` FAITHFUL (refuted, CE-0145); `std.Queue.Concurrent.seqSpec` note accurate (open); Q5 lemmas state what they claim; dropping the Q3 paths `jp1_done`..`jp3_done`, `jp5_res`, `jp6_res` is justified. Gate PASS on conditions:
- C1: CI green on `67b463b` (run 49642895715), with the difftest self-test inside its 60 s limit. Replaces review 29 C1.
- C2: one `paranoid.yml` and one sharded `paranoid-heavy.yml` run on a commit that contains `67b463b`. Replaces review 29 C2.

CI facts at the gate (orchestrator, `gh run list`): run 49579829310 on `c10be6e` passed (it contains `20f9b8e`, so review 28 C1 is met in its letter). Run 49606616004 on `7fce046` failed only the difftest self-test time check (60.2 s against the 60 s limit; earlier CI runs 42.6–54.8 s).

Review 30 low notes, handled here (raw notes are not edited):
- N1 (wiki claim on the PR #4630 twin): fixed by the reviewer.
- Audit X3 (`raw/project-decisions/2026-12-15-phase8-track-n5-audit.md`) also applies to `Resource.scala:509` and `Resource#mapK`. Recorded here and in `wiki/methodology/phase8-search.md`.
- Q4 chains `jpB_F`, `jpC_F` are superseded by the Q5 chains. Track Q6 marks them in their doc comment (heavy module, needs `check_heavy_module.sh`).

## Decision 93: batch 8.11 = tracks Q6 and N6, plus small track T1

- Track Q6 (proof): finish `std.Queue.Concurrent.seqSpec` from Q5: child chain set (about 30 kinds) with a next-position lemma per kind and the per-op facts that match each op to `specOp`; root chain set and its next-position lemmas; the `run`/`idle` predicates from the Q5 design, the 8 `Spec` obligations and `concSeqSpec_proven`. Bug ids CE-0150..CE-0159, codec namespaces 155–159.
- Track N6 (search, sixth round): CE-0145 follow-ups first (other `allocatedCase` users: `Hotswap`, `Resource#attempt`, `Resource.both`/`par` paths, `mapK`, `evalOn`, `Resource.scala:509`; check each for the same early-call pattern and whether it is the same root cause); then `IO.race`/`both` cancel paths, `Ref.modify`/`MapRef`, `Dispatcher`/`Supervisor` edge cases not yet covered. Bug ids CE-0146..CE-0149, codec namespaces 161–164.
- Track T1 (small, infra): the difftest self-test is close to its 60 s limit in CI (60.2 s on `7fce046`). Make `difftest/py/selftest.py` faster without changing the limit, any threshold, sample size or coverage check (profile first; speed up the code paths, for example caching or avoiding repeated work). Show the before/after timings and that every check still runs with the same parameters.

## Decision 94: process

Rules from decisions 90 and 92 stay: track K2 gets an independent review of its workflow change before merge. Track T1 changes a CI gate script: an independent check that no check, threshold or sample size changed before merge. Review batch 31 reviews Q6 and N6 when both are merged.
