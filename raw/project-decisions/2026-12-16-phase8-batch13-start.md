# Phase 8 batch 8.12 gate and batch 8.13 start (decisions 97–98)

Date: 2026-12-16. Source: review/2026-12-16-review-batch-32.md (head 6745463), CI job logs, orchestrator decision.

## Batch 8.12 gate

Review batch 32: `std.Dispatcher.canceledFutureFails` FAITHFUL (refuted, CE-0147, track N7); `std.Queue.Async.seqSpec` FAITHFUL (proven, track Q7). Audit: 127 entries, 9 proven, 26 refuted, 92 open. No blockers. Gate PASS on conditions:
- C1: CI green on `3ad2cc1` or a later commit that contains it. This includes the difftest self-test inside its 60 s limit and the heavy audit of `DispatcherFuture`, `QueueFamL`, `QueueAsyncFam` and `QueueAsyncSpec` (axioms only `propext`, `Classical.choice`, `Quot.sound`). Replaces review 31 C1.
- C2: one `paranoid.yml` and one sharded `paranoid-heavy.yml` run (after the K2 review and merge) on a commit that contains `3ad2cc1`. Replaces review 31 C2.

CI facts at the gate (orchestrator, job log of run 49698787403, job 153090639174):
- The "Difftest runner (Scala)" job on `8d93d3d` failed in the self-test step: `run.sh` exited 1 with `org.scalasbt.ipcsocket.NativeErrorException: [98] Address already in use`. Cause: the same T1 race as run 49663838712. Concurrent `run.sh` processes started sbt at the same time. `8d93d3d` comes before the fix `14953c1` (`flock` in `run.sh`). The `sbt test` step of that job passed (1656 tests).
- Runs on `14953c1`, `b673475` and `56bf8ba` were cancelled by newer pushes. Run 49715771495 on `3ad2cc1` is the first run with the fix.

Review 32 notes, handled here (raw notes and old reviews are not edited):
- N1: `bugs/CE-0147.yaml` now says that issue #2448 was opened by a user, with no labels and no milestone, and that its 2022-06-19 comment is about the proposed fix.
- N5: blank line added between the N7 and Q7 entries of `wiki/log.md`.
- N2, N3, N4: given to track N8 (below).
- N6: the reviewer's confidence is 0.85; C1 covers the missing build of the new heavy modules.

## Decision 97: batch 8.13 = tracks Q8 and N8

- Track Q8 (proof): `std.Queue.twinSeq`. Reuse the Q6 and Q7 results (`concSeqSpec_proven`, the Async seqSpec theorem, `QueueConcCore.outcomes_of_child`). The registry note of `twinSeq` lists the remaining gaps. Test the statement against the real library first. Bug ids CE-0150..CE-0159, codec namespaces 155–159.
- Track N8 (search, eighth round):
  1. Review 32 N3: state and settle a companion row for CE-0147: when the task is not canceled, the result `Future` of `Dispatcher#unsafeToFutureCancelable` holds the task's result (wrong-function test against "always fail").
  2. Review 32 N2: add a reproducer scenario or a Lean run for a cancel before the task starts, or mark the claim in CE-0147 as by reading only.
  3. Review 32 N4: record the finalizer throw-vs-raise difference (`reportError` skipped for a thrown finalizer) as a candidate, or explain why it is not a defect. Cite track N row N3 (`40a7dde791`, `4764d05e48`).
  4. New candidates in modelled areas with the fewest earlier search rounds (pick from the round tables in `wiki/methodology/phase8-search.md`).
  Bug ids CE-0148..CE-0149 and CE-0160..CE-0164; codec namespaces 163–164 and 165–169 (check for collisions first).

## Decision 98: process

Rules from decisions 90, 92, 94 and 96 stay: track K2 gets an independent review of its workflow change before merge (no check, kernel, threshold or sample size dropped). Any change to a CI gate script gets the same independent check. Review batch 33 reviews Q8 and N8 when both are merged. Track briefs say: cite source lines at `v3.7.1` with `git show v3.7.1:<path>`.
