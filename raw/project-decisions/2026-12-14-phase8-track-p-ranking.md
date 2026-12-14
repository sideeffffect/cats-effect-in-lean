# Phase 8 batch 8.2, track P: ranking of the open entries for proof (2026-12-14)

Own notes of track P (agent notes, source for wiki/methodology/phase8-proofs.md). Written before
the proof work, as the task asks (Phase 8 step 4, decision 73).

## Scope

94 open entries (89 `Registry.lean`, 5 `RegistryHeavy.lean`) at `cb91254`. Track G owns 8 gap
entries (SyncIO fatalTwin, bracketFull pureUse, guaranteeIsGuaranteeCase, 3 Resource, 2 MapRef)
and the `*.noPoll` tools: not ranked for this track (the `*.noPoll` entries are ranked, but only
for a note on the missing invariant).

## Criteria

- (a) value: a twin (source a) or an undisputed invariant (source b) ranks above a docs sentence.
- (b) evidence: the bounded search (wiki/methodology/phase8-search.md) found no violation.
- (c) feasibility: the size of the state space that a proof must cover, and the lemmas that
  exist. Facts that decide (c):
  - Only 3 entries are proven in the project (two MonadCancel laws where `fa` never runs, one
    GenSpawn law). All three use a finite family of states and kernel evaluation.
  - `Proofs/Lemmas/Frame.lean` (F1, F1b, F2: cells and tables only grow) holds for all runs.
    The race invariant of track P (Phase 6, raw/cats-effect/2026-11-10-race-invariant-track-p-notes.md)
    still misses parts S, F3, F4, H, P1, P2, C. Every entry that quantifies over user programs
    (`ws`, `fa`, `UserEnv u` with `WellFormed`) and over all schedules needs most of them
    (handle secrecy H, the runtime grammar S, a control invariant per mirror).
  - `Proofs/Lemmas/CertP.lean` closes an exact reachable set for one closed program, by kernel
    evaluation. It does not cover a statement over unbounded inputs.
  - The closure codec (`Model/Codec.lean`) puts captured values into the closure id
    (`2 * valToNat c + 1`). A free variable in a captured value stops kernel reduction at every
    closure call; roundtrip lemmas (`natToVal_valToNat`, `cloOfId_libFn`) exist.

## Ranking

| # | Entries | (a) value | (b) evidence | (c) feasibility | Plan |
|---|---|---|---|---|---|
| 1 | `std.Queue.Synchronous.tryHandoff` | Scaladoc (`QueueSource.tryTake`, `QueueSink.tryOffer`, `Queue.synchronous`): the element passes, no loss | 3 wrong functions kernel-checked; witness | **highest**: one fixed schedule (`[]`), no user code, one free value `x`; the run is one path | prove: symbolic run with `x` free, closure calls by roundtrip lemmas, fuel by a halt lemma |
| 2 | `std.Mutex.lock.seqSpec` | Scaladoc (`Mutex.scala:41-42`), one fiber | battery, smoke | medium: one fiber, any script of `lock`/`lockNested`, any preemption; needs (i) a single-fiber schedule lemma (preempt only stutters) and (ii) a per-op lemma over a `Deferred` table of any length (each `lock` makes a `WaitingCell`) | try after 1 |
| 3 | `std.Semaphore.seqSpec` | Scaladoc, one fiber | battery, smoke (semsmoke) | medium-low: as 2, plus free permit numbers and 6 ops | after 2 |
| 4 | `std.AtomicCell.seqSpec`, `std.Queue.*.seqSpec` (2), `std.Dequeue.seqSpec`, `std.PQueue.seqSpec`, `std.Queue.twinSeq` | twin (twinSeq) or Scaladoc | smoke 0 violations | low: as 2–3 with larger mirrors (AtomicCell runs on Mutex; Queue twins need two runs) | reuse the lemmas of 2–3 |
| 5 | `core.IO.raceOutcome.isWinnerOutcome`, `core.IO.race.combNoLeak`, `combCanceledNoLeak`, `core.IO.timeout.noLeak` | invariant (no leaked fiber), source b | leaksmoke 2 × 2,808,000 runs | low: needs the race invariant parts S, F3, F4, H, P1, P2, C (all user programs, all schedules) | not this batch |
| 6 | `core.IO.guarantee.finalizerOnce.noPoll`, `core.IO.bracket.releaseOnce.noPoll` | invariant (finalizer exactly once) | bracketsmoke 200,000 runs | low: needs a finalizer-stack invariant of the root fiber (each finalizer pushed once, popped once, run once while `UserNoPoll` holds) over all user programs and schedules, plus S and H for the user fibers | not this batch; note the missing invariant |
| 7 | `laws.MonadCancelLaws.uncancelablePollIsIdentity.IO`, `onCancelAssociatesOverUncancelableBoundary.IO` | law (source a) | lawsmoke, 0 differences | low: a simulation between two runs for every `fa` (extra mask frames, extra iterations that other fibers can fill) | not this batch |
| 8 | Semaphore, Mutex, Latch, Barrier, Supervisor, Dispatcher, AtomicCell, Dequeue, PQueue, Queue, Hotswap safety entries (`noLoss`, `noDup`, `fifo`, `atMostK`, `runsOnce`, `closedRejects`, …) | invariants | smoke 0 violations | low: H (harness cells are secret from user code) + a control invariant per mirror | not this batch |
| 9 | `*.noDeadlock`, `*.takerLiveness`, `*.awaitCompletes`, `parTraverseN.*` | liveness and completion | smoke | lowest: an observation at every halted run over every schedule and fuel; needs 8 plus a progress argument | not this batch |

## Decision

Start with 1. It is the only open entry with one fixed schedule and no user code, so a complete
proof is in reach without the missing invariants. Then try 2 (it gives a reusable single-fiber
schedule lemma for 2–4).
