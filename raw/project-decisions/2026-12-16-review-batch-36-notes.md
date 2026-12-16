# Review batch 36 notes (2026-12-16): Phase 8 batch 8.16 gate

Source: own work of the independent reviewer. Review file: `review/2026-12-16-review-batch-36.md`. Range `97778e2..dffe0ba` (tracks Q11 and N11). Read only; no build, Lean, sbt, scala-cli or difftest run.

## Verdicts

- `std.Queue.Concurrent.seqSpec`, `std.Queue.Async.seqSpec`, `std.Queue.twinSeq.ordinary`, `std.Queue.twinSeq.finite` (proven) and `std.Queue.twinSeq` (open): stay FAITHFUL after the Q11 refactor. Theorem types, `Props/`, `Proofs/Phase7/`, `Model/`, `Std/` are not in the diff.
- `core.IO.guaranteeCase.finalizerErrorKeepsPrimary` (refuted, CE-0160): FAITHFUL as the conjunction `guaranteeCaseKeepsPrimary ∧ bracketCaseKeepsPrimary`. Closes review 35 N2.

## Facts checked

- `OneChildHarness.Harness`: 17 `Prop` fields, no defaults. `qHI` fills each with an unchanged Q3–Q7 lemma; `dHI` with 17 new `d_*` theorems (symbolic runs). No field is assumed.
- `DequeueHI.dhenv_callV_lib` is proved by `simp only` over the real `ofId?`/`objOf?`/`call?` functions and `rfl`; `dHI_env : dHI.env = henv PQueue.natLe := rfl`, the environment of every Dequeue statement (`Props/Phase7/Dequeue.lean:390-396`).
- v3.7.1 `IO.scala:370-371` (`bracketCase`), `:1826-1830` (`bracketFull`), `:523-530` (`guaranteeCase`), `:305-325` (`IO#bracket` Scaladoc). `Model/Bracket.lean:296-302`, `:363-366`, `:419-422` mirror them (not changed).
- v3.7.1 `Resource.scala:900-902`: `make(acquire)(release) = apply(acquire.map(a => a -> release(a)))`; `:826-831` `apply` keeps the built `F[Unit]`. A throwing `make` release fails the acquire; `use` never runs. Reproducer case E of CE-0160 shows this, not `IO.scala:527`.
- v3.7.1 `Resource.scala:443-444`: `onFinalizeCase(f) = Resource.makeCase(F.unit)((_, ec) => f(ec)).flatMap(_ => this)`; an always-throwing `f` throws on the eager `Outcome.canceled` call (`IO.scala:525`).
- `IOLocal#asLocal`: at `v3.6.0` and `v3.6.3` (`IOLocal.scala:243`), not at `v3.5.7`; `asLocal[F]` first at `v3.7.0`. v3.7.1 `IOLocal.scala:247-269`: `local` calls `self.modify(e => f(e) -> e)`.
- v3.7.1 `GenConcurrent.scala:321-325`: `parTraverseN_` resurfaces a self-cancel with `poll(F.canceled)`.
- Issue #3396 (read): "Timeout on a canceled IO", closed.
- Registry recount: 133 entries, 11 proven, 29 refuted, 93 open (`Registry.lean` 112: 2/22/88; `RegistryHeavy.lean` 21: 9/7/5). Inventory not in the diff: 3255 rows (1863 excluded, 1305 todo, 87 modelled).
- CI: last green heavy audit on `3ad2cc1` (run `49715771495`, 76 minutes). Run `49752443708` on `dfeefc7`: all per-module jobs green, the aggregate audit cancelled at 90 minutes. Runs on `7e1ec65`, `97778e2` cancelled; `08390ae` in progress; `dffe0ba` pending.

## Gate

Batch 8.16: PASS on C1 (CI green on `dffe0ba` or later, with the heavy audit of the Q11 modules, the changed Queue chain, the review 33–35 modules and `FinalizerThrowRaise`, axioms of the listed theorems; must be met before the batch 8.17 gate, else the dependent rows are HOLLOW and that gate fails; T2 must not drop a module or a check) and C2 (both paranoid workflows on a commit with `dffe0ba`; only the three Q7 pairs may be red).

## Notes for the next batch

- N1: fix the CE-0160 Resource claim (`make` is eager; use `makeCase` with an `Errored`-only throw, probe T4a; record its output).
- N2: `queueTwin` first gives little evidence with one fiber; consider `seqSpec` first or say why not.
- N3: budget CI time before Q12 adds heavy modules.
- N4: add `bracketCaseKeepsPrimary_refuted` to the axiom check.
- N6: `asLocal` exists since 3.6.0; only `asLocal[F]` is new in 3.7.0.

## Lessons

- When a record says "same cause through another API", read the other API's code path. A constructor can call the user function at a different time (here `Resource.make` calls `release(a)` when the acquire finishes), and then the output looks the same for a different reason.
- For a refactor of proven modules, the cheap and complete check is: the statement lines are not in the diff, the `Props` files are not in the diff, and the generic record has no default field values, so each instance must prove every field.
- A CI timeout that names no module is not a proof failure, but it leaves every row of the job unchecked. Make the condition blocking for the next gate instead of downgrading verdicts now.
