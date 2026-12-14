# Phase 8 batch 8.2, track P: settling open entries by proof (2026-12-14)

> Sources: Lean model and proofs (`Proofs/Phase8/SyncHandoff*.lean`), Cats Effect v3.7.1 `std/shared/src/main/scala/cats/effect/std/Queue.scala:139-148, :274-290, :347-353`, the real-library check `spikes/sync-handoff/HandoffCheck.scala`
> Raw: [Track P ranking](../../raw/project-decisions/2026-12-14-phase8-track-p-ranking.md), [Track P proof notes](../../raw/project-decisions/2026-12-14-phase8-track-p-proof-notes.md), [review batch 22 notes](../../raw/project-decisions/2026-12-14-review-batch-22-notes.md)

## Overview

Phase 8 step 4 (decision 73): settle open registry entries by proof. Track P ranked the 94 open entries, then proved the top one.

Result: **`std.Queue.Synchronous.tryHandoff` is proven** (`Proofs.Phase8.SyncHandoff.syncHandoff_proven`). All other entries stay open.

## Ranking

Criteria: (a) value (twin or invariant above a docs sentence), (b) evidence from the batch 8.1 search, (c) feasibility.

| # | Entries | Feasibility | State |
|---|---|---|---|
| 1 | `std.Queue.Synchronous.tryHandoff` | one fixed schedule, no user code, one free value | **proven** |
| 2 | `std.Mutex.lock.seqSpec` | scripts of any length, all schedules | open: needs a single-fiber schedule lemma and a Mutex state invariant (registry note) |
| 3 | `std.Semaphore.seqSpec` | as 2, plus free permit counts | open |
| 4 | AtomicCell, Queue, Dequeue, PQueue `seqSpec`, `std.Queue.twinSeq` | as 2–3 with larger mirrors | open |
| 5 | race/timeout no-leak entries | race invariant parts S, F3, F4, H, P1, P2, C | open |
| 6 | `*.noPoll` (guarantee, bracket) | finalizer-stack invariant (each finalizer pushed once, popped once, run once) plus S and H | open |
| 7 | MonadCancel laws on IO | a simulation between two runs for every `fa` | open |
| 8 | std safety entries | H plus a control invariant per mirror | open |
| 9 | liveness and completion | 8 plus a progress argument | open |

Full reasons: the raw ranking note.

## Method for a fixed run with a free value

The statement fixes the schedule (`[]`) and quantifies over the element `x` and the fuel. The proof is a chain of explicit states.

1. **Print the run.** `scripts/sync_handoff/Gen.lean` runs the model with a marker value and prints every state with `x` free. It prints every closure id as `2 * valToNat (V) + 1` (lib) or `2 * valToNat (V)` (user).
2. **Generate.** `scripts/sync_handoff/build.py` writes `SyncHandoffA.lean` (65 steps) and `SyncHandoffB.lean` (75 steps): one theorem per step, the chain, and the observation of the last state.
3. **Close each step** with `step_norm` (`SyncHandoffTactic.lean`). It keeps the user env abstract, evaluates with kernel whnf up to each closure call, and rewrites the call with the codec roundtrip lemma `henv_callV_lib`.
4. **Fuel.** `obs_of_chain`: with schedule `[]` only the listed states are reachable for any fuel, and only the last is halted.

Cost: about 70 s and 1.8 GB for all three modules. Not a heavy module.

Kernel facts behind this method: [Kernel evaluation](../lean/kernel-evaluation.md#free-variables-and-closure-ids-track-p-phase-8).

## Real-library check

`spikes/sync-handoff/HandoffCheck.scala` runs the same two programs on a FIFO executor (the schedule `[]`), for 225 element values and `null`.

- v3.7.1: A 225/225, B 225/225, null passes, `CHECK OK syncHandoff`.
- series/3.x (`3.7.1-89-de84c01`): same.
- Random `TestControl` seeds (not covered by the statement): 998/2000 hand over in each run; in the others the `try*` fiber runs before the partner waits.

`TestControl.executeEmbed` without a seed is not FIFO (random TestContext seed). Use an own FIFO executor or difftest replay mode for the schedule `[]`.

## Limits

- The method needs one closed run. It does not cover statements over scripts of any length or over all schedules (ranks 2–9).
- Review batch 22: FAITHFUL (proven). The schedule `[]` encodes the documented precondition (the partner already waits); the row is one scenario (FIFO schedule, one partner, no cancel), as review batch 14 N1. Wrong functions (`tryTake` drops, `tryOffer` always `false`, `tryOffer` drops) break it (batch 14, kernel); a deadlock is a result and breaks it too; only a queue that never stops satisfies the "run that stops" form.
- The generated files are large (0.8 MB and 1.0 MB). Regenerate them with the two scripts; the output is byte-identical.

## See Also

- [Phase 8 search (track E)](phase8-search.md)
- [Project plan](project-plan.md)
- [Queue families model](../cats-effect/queue-families-model.md)
- [Kernel evaluation](../lean/kernel-evaluation.md)
- [Certificate checks](../lean/certificate-checker.md)
- [Registry and audit](registry-and-audit.md)
- [Review batch 22](../../review/2026-12-14-review-batch-22.md)
