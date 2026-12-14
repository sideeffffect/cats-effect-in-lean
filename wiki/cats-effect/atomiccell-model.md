# AtomicCell model

> Sources: Cats Effect v3.7.1 (`std/.../AtomicCell.scala`, `std/.../Mutex.scala`, `kernel/.../Ref.scala`, `kernel/jvm-native/.../SyncRef.scala`, `kernel/.../Resource.scala:572-573`, `core/.../IO.scala`); cats-core 2.13.0 (`FlatMap.scala:107-108`, `SemigroupalArityFunctions.scala:29-30`, `TupleSemigroupalSyntax.scala:40`); own Lean, difftest, kernel and smoke runs, 2026-11-30
> Raw: [Track A notes](../../raw/cats-effect/2026-11-30-track-a-atomiccell-notes.md); [C2-C5 notes](../../raw/project-decisions/2026-12-14-review-batch-19-conditions-c2-c5-notes.md); [Review batch 19 notes](../../raw/project-decisions/2026-12-14-review-batch-19-notes.md) (2026-12-14: all entries FAITHFUL, gate PASS on C1; conditions C1-C5 in `review/2026-12-14-review-batch-19.md`)

## Overview

Phase 7, batch 7.3, track A. Mirror of `std.AtomicCell` with `F = IO`: both implementations as twins (`AsyncImpl`: `var` + `Mutex`, what `AtomicCell[IO].of` builds; `ConcurrentImpl`: `Ref` + `Mutex`, the `of` of a `Concurrent`-only `F`), the factories `of` and `empty`, and the 11 operations. Difftest ops `ac*` (format v2). Four registered statements, all `open`, each with a kernel-checked satisfiability witness; the decision 63 battery is complete (46 variants). No bug found. Codec namespaces 110 (closures), 111-113 (Props harness).

## Files

| File | Content |
|---|---|
| `CatsEffectInLean/Std/AtomicCell.lean` | Mirror (`AL` closures, `opIO`, `ofIO`, `emptyIO`); variants for the battery |
| `CatsEffectInLean/Props/Phase7/AtomicCell.lean` | Harness (`HS`, `SQ`, behaviours `BH`), `seqSpec`, the 4 statements |
| `CatsEffectInLean/Proofs/Phase7/AtomicCellDefs.lean` | `UserOK u0`, `breaks_of_*` lemmas (default build) |
| `Proofs/Phase7/AtomicCellBattery{A,B,C}.lean`, `AtomicCellWitness.lean`, `AtomicCellWitnessConc.lean` | Kernel runs (lean_lib `HeavyProofs`, decision 69) |
| `tools/AcSmoke/Main.lean` | `lake exe acsmoke`: random-schedule smoke of the statements and variants |
| `difftest/cases/gen_atomiccell.py`, `atomiccell.jsonl` | 36 fixed difftest cases |

## Mirror facts

- `of` chooses by the instance (`AC:133-139`); `IO` is `Async`, so the `ConcurrentImpl` twin needs `AtomicCell.concurrent` (`private[effect]`; the difftest reaches it from package `cats.effect`).
- Every write except `set` goes through `evalModify` (`CommonImpl`, `AC:173-187`, and the abstract defaults `AC:73-112`). The mirror keeps each Scala lambda as its own closure (`pureK`, `updK`, `gauK`, `uagK`, `constK`, `euK`, `egauK`, `euagK`).
- `ConcurrentImpl` commits with `ref.set(a).as(b)` (two steps), `AsyncImpl` with one `F.delay { cell = a; b }`. `get` takes no lock in both.
- `lock.surround(fa)` = `lock.use(_ => fa)`: `Mutex.lockUseIO` of `Model/Mutex.lean`. The lock is not reentrant: an operation on the same cell inside an effect blocks (difftest `ac-reentrant-*`).
- User functions are closure ids: they raise, suspend, cancel themselves, and race with cancel (the run loop calls them); pure ones are called inline by the mirror closures through the dispatcher.

## Statements

| Id | Claim | Witness / wrong function |
|---|---|---|
| `std.AtomicCell.seqSpec` | One fiber, any script of all operations, either implementation and factory: every run that stops ends `Succeeded(final)` with exactly the specified answers and one marker per effect run | `seq_sat_*`; battery (46) |
| `std.AtomicCell.evalModify.exclusive` | All user code (`UserOK`), fibers, cancels, schedules: at most one counted `eval*` effect runs at a time | `excl_sat`; variant 100 (no lock) gives 2 |
| `std.AtomicCell.noLostUpdate` | `+1` updates (succeed, raise, self-cancel), readers, cancels, joins: `Succeeded(fin)` (lock free at the end), `init + okJoined ≤ fin ≤ init + okOps`, joined outcomes match the behaviour, reader values non-decreasing in `[init, fin]` | `nlu_sat`; `update` drops |
| `std.AtomicCell.implTwin` | `AsyncImpl` and `ConcurrentImpl`: same halts and traces, both directions | `twin_sat`; one-sided `twin_oneSided` (C2); companions `seqSpec`, `noLostUpdate`, `exclusive` |

## Review batch 19, C2 (2026-12-14)

- A variant that breaks both implementations alike meets `acTwin` by design (it compares the two). The companions reject those variants: `acSeqSpec` (the battery, both `k`), `acNoLostUpdate`, `acExclusive`.
- One-sided variants: `oneSided + v` (`oneSided = 200`) applies `v` to `ConcurrentImpl` only. `AtomicCellTwin.twin_oneSided` refutes `acTwinV (oneSided + vcode 0 2)` (`ConcurrentImpl.get` drops) in the kernel.
- Method: the negation needs every fuel and schedule of the other side. A closed-state certificate ([Certificate checks](../lean/certificate-checker.md)) of the `ConcurrentImpl` side (559 states, one fiber) lists every observation; none is `Succeeded(5)`, the `AsyncImpl` result. A `set` drop with a writer fiber has 4,154 states (not used).
- Details: [C2-C5 notes](../../raw/project-decisions/2026-12-14-review-batch-19-conditions-c2-c5-notes.md).

## Results (2026-11-30)

- Smoke (`lake exe acsmoke 100`): Cats Effect v3.7.1 (variant 0) has 0 violations in 100 random samples of each statement (all `acSeqSpec` samples in the domain). Variant 100 breaks `acExclusive` in 19 of 100. Every meaningful battery variant breaks `acSeqSpec` or `acNoLostUpdate` in random samples; the variants that never break are the rows marked meaningless (`get`/`set` doubles, `of`/`empty` drops and doubles). `acTwin`: 100 of 100 FIFO samples equal.
- Kernel (lean_lib `HeavyProofs` (moved from `TwinChecks` at the merge of decision 69), machine under load 25-65): battery parts A 1:14 (3.2 GB), B 3:37 (4.9 GB), C 2:37 (5.3 GB); `AtomicCellWitness` 3:17 (3.1 GB); `AtomicCellWitnessConc` 2:49 (6.1 GB). An 11-operation script run needed more than 6 GB and 3 min alone: witnesses use one-operation scripts. Twelve `decide +kernel` goals in one `refine` hit the heartbeat limit: one theorem per run.

## Difftest counts (2026-11-30)

Final generator and harness, seeds 121-123, `opcount.py --boost tpl_ac=50`: 184,002 of 184,002 cases agree, 0 mismatches. Agreeing cases per op: `acOf` 97,020; `acEmpty` 51,894; `acGet` 148,914; `acSet` 62,907; `acGetAndSet` 66,198; `acModify` 69,448; `acUpdate` 69,442; `acGetAndUpdate` 66,290; `acUpdateAndGet` 66,289; `acEvalModify` 82,854; `acEvalUpdate` 83,066; `acEvalGetAndUpdate` 69,694; `acEvalUpdateAndGet` 69,506 (each above 17,000 per seed). An earlier run with the previous generator (seeds 111-113): 168,000 of 168,000. Fixed cases: 36 of 36.

## Gotchas

- A closure code that embeds another closure reference doubles in size per level, and the difftest decodes codes at every step (quadratic `bitsLE`). The first `update` chain had 23,427-bit codes and took 0.5 s per operation. Keep handles out of object closures (store `.ref q`, rebuild the id) and keep captured environments small. Same lesson as track V.
- To profile a compiled Lean exe here: `perf` is not permitted and `ptrace_scope = 1`; start the exe under `gdb -batch -ex run -ex "thread apply all bt"` and send it SIGINT.

## See Also

- [MapRef model](mapref-model.md) (track M, same harness pattern)
- [Semaphore and Mutex model](semaphore-mutex-model.md)
- [Supervisor model](supervisor-model.md)
- [Differential testing](../methodology/differential-testing.md)
- [Agent workflow and review protocol](../methodology/agent-workflow.md)
