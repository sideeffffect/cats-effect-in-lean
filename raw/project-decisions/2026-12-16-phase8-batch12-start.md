# Phase 8 batch 8.11 gate and batch 8.12 start (decisions 95–96)

Date: 2026-12-16. Source: review/2026-12-16-review-batch-31.md (head d2f6242), CI run list, orchestrator decision.

## Batch 8.11 gate

Review batch 31: `std.Queue.Concurrent.seqSpec` FAITHFUL (proven, track Q6); `kernel.Resource.guaranteeCase.releaseOnFinError` FAITHFUL (refuted, CE-0146, track N6). Audit: 126 entries, 8 proven, 25 refuted, 93 open. No blockers. Gate PASS on conditions:
- C1: CI green on `8d93d3d` or a later commit that contains it, with the difftest self-test inside its 60 s limit. Replaces review 30 C1.
- C2: one `paranoid.yml` and one sharded `paranoid-heavy.yml` run (after the K2 review and merge) on a commit that contains `8d93d3d`. Replaces review 30 C2.

CI facts at the gate (orchestrator, `gh run list`):
- Run 49663838712 on `176930a` failed in the difftest self-test step. Review 31 calls this an infrastructure fault. It is not: it is a race from track T1. Concurrent `run.sh` processes each started sbt to build the class path on a new checkout, and one failed on the sbt boot lock. Fixed in `14953c1` (`flock` in `run.sh`; note `2026-12-16-run-sh-classpath-lock.md`). Track Q6 saw the same failure once locally.
- The proof jobs of that run were green; it built `QueueConcSpec`, checked its axioms and replayed it with leanchecker (review 31).

Review 31 notes, handled here (raw notes and old reviews are not edited):
- N1, N2: line citations in `bugs/CE-0145.yaml` and `bugs/CE-0146.yaml` corrected to v3.7.1 (`Resource.scala:508` strict `poll(continue(...))`, `:509` `onCancel`, `:510` `onError`).
- N3: the Q6 registry note now starts with a status sentence; the older "Open." sentences are marked as history.
- N4: the `rGuaranteeCase` generator template is off by default; CI checks it through the 73 fixed replay cases. Accepted (same as `resthrow`).
- N5: check line citations at the pinned tag (`git show v3.7.1:<path>`), not on another branch. Added to the track briefs.
- The track N6 claim that review 30 cited the wrong line (`:509` against `:508`) is wrong; review 30 was right at v3.7.1 (review 31).

## Decision 95: batch 8.12 = tracks Q7 and N7

- Track Q7 (proof): `std.Queue.Async.seqSpec`, then `std.Queue.twinSeq` if time allows. Reuse the generic coupling proof `QueueConcCore.outcomes_of_child` (any child interface `ChildI`). Needed: decoder equations for the async queue objects, ring-buffer steps in frame form (family chains, `fsym_run`), the async child dispatcher and its `ChildI`. Test the statement against the real library first (extend `spikes/queue-conc-seq` to the async kinds). Bug ids CE-0150..CE-0159, codec namespaces 155–159.
- Track N7 (search, seventh round): IO-level twins of the Resource leaks and user-callback robustness: a finalizer that throws in `IO.guaranteeCase`/`bracketCase`/`onCancel`; an `async` callback called twice or after cancel; `IO.timeout`/`timeoutTo`, `raceOutcome`; `Dispatcher`/`Supervisor` edge cases not yet covered. Bug ids CE-0147..CE-0149, codec namespaces 162–164.

## Decision 96: process

Rules from decisions 90, 92 and 94 stay: track K2 gets an independent review of its workflow change before merge (no check, kernel, threshold or sample size dropped). Any change to a CI gate script gets the same independent check. Review batch 32 reviews Q7 and N7 when both are merged. Track briefs say: cite source lines at `v3.7.1` with `git show v3.7.1:<path>` (review 31 N5).
