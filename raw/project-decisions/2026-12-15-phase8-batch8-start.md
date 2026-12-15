# Phase 8 batch 8.7 gate and batch 8.8 start (decisions 87–88)

Date: 2026-12-15. Source: review/2026-12-15-review-batch-27.md (head 0d95acb), orchestrator decision.

## Batch 8.7 gate

Review batch 27: CE-0143 row FAITHFUL; `core.IO.timeoutTo.uncancelableNoFallback.pos` HOLLOW (wrong-function test: an "always error" `timeoutTo` keeps the token at 0). Gate PASS on conditions:
- C1: CI green on a commit that contains `a1af71d` (a later docs-only commit counts).
- C2: restate `.pos` with "returns the source's outcome" (or a companion row) and add a kernel check that an "always error" `timeoutTo` breaks it, before any proof attempt.
- C3: one `paranoid.yml` and one sharded `paranoid-heavy.yml` run on a commit that contains `a1af71d` (track K2).

## Decision 87: batch 8.8 = tracks N3 and Q3

- Track N3 (search, third round): close C2 of review 27 (restate `.pos`, wrong-function kernel check), fix the citation slips N1 in Lean files, registry note, bug record and reproducer, add the review-27 duplicate queries to CE-0143; then new candidates D1 (`Deferred`: `complete` true once, no lost wake-up, `AsyncDeferred` twin) and G1 (`guarantee` as `IO.unit.bracket`). Bug ids CE-0144..CE-0149, codec namespaces 153–154.
- Track Q3 (proof): full end state of the blocking segments (review 27 N6), the child's last step (join callback), `cede`, root join paths, drain loop, coupling invariant and `MultiFiber.Spec` instance for `std.Queue.Concurrent.seqSpec`. Bug ids CE-0150..CE-0159 (Q2 used none), codec namespaces 155–159.

## Decision 88: track K2 keeps running

Track K2 (sharded `paranoid-heavy.yml`) continues in parallel. It uses GitHub runners and little local memory, so three tracks do not break the memory rule (decision 85). Its workflow change needs an independent review before its run counts for C3.
