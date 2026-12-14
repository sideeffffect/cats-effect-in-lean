# Phase 8 tracks P and P2: settling open entries by proof (2026-12-14)

> Sources: Lean model and proofs (`Proofs/Phase8/SyncHandoff*.lean`, `SingleFiber*.lean`, `SeqEnv.lean`, `SymRun.lean`, `MutexSeqSpec.lean`, `SemSeqSpec.lean`), `spikes/mutex-seq/MutexSeqCheck.scala`, `spikes/sem-seq/SemSeqCheck.scala`, Cats Effect v3.7.1 `std/shared/src/main/scala/cats/effect/std/Queue.scala:139-148, :274-290, :347-353`, the real-library check `spikes/sync-handoff/HandoffCheck.scala`
> Raw: [Track P2 Mutex proof notes](../../raw/project-decisions/2026-12-14-phase8-track-p2-mutex-proof-notes.md), [Track P2 Semaphore proof notes](../../raw/project-decisions/2026-12-14-phase8-track-p2-semaphore-proof-notes.md), [Track P ranking](../../raw/project-decisions/2026-12-14-phase8-track-p-ranking.md), [Track P proof notes](../../raw/project-decisions/2026-12-14-phase8-track-p-proof-notes.md), [review batch 22 notes](../../raw/project-decisions/2026-12-14-review-batch-22-notes.md)

## Overview

Phase 8 step 4 (decision 73): settle open registry entries by proof. Track P ranked the 94 open entries, then proved the top one.

Result of track P (batch 8.2): **`std.Queue.Synchronous.tryHandoff` is proven** (`Proofs.Phase8.SyncHandoff.syncHandoff_proven`).

Result of track P2 (batch 8.3): **`std.Mutex.lock.seqSpec` is proven** (`Proofs.Phase8.MutexSeq.mutexSeqSpec_proven`) and **`std.Semaphore.seqSpec` is proven** (`Proofs.Phase8.SemSeq.semSeqSpec_proven`, heavy module), each for all scripts and all schedules (the Semaphore also for all permit counts `k`).

## Ranking

Criteria: (a) value (twin or invariant above a docs sentence), (b) evidence from the batch 8.1 search, (c) feasibility.

| # | Entries | Feasibility | State |
|---|---|---|---|
| 1 | `std.Queue.Synchronous.tryHandoff` | one fixed schedule, no user code, one free value | **proven** |
| 2 | `std.Mutex.lock.seqSpec` | scripts of any length, all schedules | **proven** (track P2) |
| 3 | `std.Semaphore.seqSpec` | as 2, plus free permit counts | **proven** (track P2) |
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

## Method for scripts of any length over all schedules (track P2)

The statement quantifies over the script and over all `PChoice` schedules. The proof has three parts.

1. **Single-fiber schedule lemma** (`SingleFiber.outcomes_of_good`, generic). With one fiber, a preemption only puts the fiber in the ready list, and the next `pick` resumes it. So it is enough to follow one run, written as families of states that take the resume tag and the fiber-table entry as parameters (`Param`). The user gives a chain from the start to a boundary family, and from each boundary family a nonempty chain (`RunF1`) to the next boundary family or to an end family (`Term`).
2. **Segments over free data.** A boundary family has the rest of the script, the `Deferred` table and the trace as free variables. One segment per op (and per branch) is a theorem for all values of these variables. Mutex: `initSeg` (2 steps), `lockSeg` (20 steps), `nestedSeg` (29 steps, blocked), `emptySeg` (1 step).
3. **The tactic `sym_run n`** (`SymRun.lean`) proves a segment. It evaluates each run-loop step with the kernel, keeps the dispatcher and the closure decoders abstract, and rewrites each blocker (dispatcher call, decoder call, stuck `Decidable` instance, a test that `simp` decides). A hypothesis of the goal can decide a `Decidable` instance (for example `h : m + 1 ≤ p`).

The boundary predicate relates the trace to the specification (`mutexSpec`, `semSpec`). Cost: `MutexSeqSpec.lean` about 3 min and 2.0 GB (default target); `SemSeqSpec.lean` 4:40 min and 2.5 GB (`HeavyProofs`, decision 69).

Semaphore specifics: a boundary family has `p` permits and no waiter (a waiting acquire blocks the only fiber for ever). There are 14 segments: one per op and branch. The argument `n` is split into `0` and `m + 1`, and `m + 1 ≤ p` (or its negation) is a hypothesis of the segment; `sym_run` uses it to decide `if n ≤ permits`.

Kernel facts behind this method: [Kernel evaluation](../lean/kernel-evaluation.md#symbolic-runs-over-families-track-p2-phase-8).

## Real-library check

`spikes/sync-handoff/HandoffCheck.scala` runs the same two programs on a FIFO executor (the schedule `[]`), for 225 element values and `null`.

- v3.7.1: A 225/225, B 225/225, null passes, `CHECK OK syncHandoff`.
- series/3.x (`3.7.1-89-de84c01`): same.
- Random `TestControl` seeds (not covered by the statement): 998/2000 hand over in each run; in the others the `try*` fiber runs before the partner waits.

`spikes/mutex-seq/MutexSeqCheck.scala` runs all 511 scripts of length 0..8 over `lock` / `lockNested`:

- v3.7.1: FIFO 511/511, `TestControl` (4 seeds) 2044/2044, default runtime 511/511, `CHECK OK mutexSeqSpec`.
- series/3.x (`3.7.1-89-de84c01`): same.

`spikes/sem-seq/SemSeqCheck.scala` runs all scripts of length 0..3 over 12 Semaphore ops (n in 0..2), for k in 0..2 (5655 runs):

- v3.7.1: FIFO 5655/5655, `TestControl` (2 seeds) 11310/11310, default runtime 5655/5655, `CHECK OK semSeqSpec`.
- series/3.x (`3.7.1-89-de84c01`): same.

`TestControl.executeEmbed` without a seed is not FIFO (random TestContext seed). Use an own FIFO executor or difftest replay mode for the schedule `[]`.

## Limits

- The fixed-run method needs one closed run. The track P2 method covers scripts of any length over all schedules, but only for one fiber and no user code (ranks 2–4).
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
- [Review batch 23](../../review/2026-12-14-review-batch-23.md): both track P2 rows FAITHFUL (proven; one fiber, no user code); the `SeqEnv` decoder copies have equality proofs (`BP.callP_eq`, `MP.callP_eq`, `go_succP`, `go_libP`), so they are not a second model
