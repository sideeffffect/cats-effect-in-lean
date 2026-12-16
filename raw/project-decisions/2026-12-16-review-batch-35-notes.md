# Review batch 35 notes (2026-12-16): Phase 8 batch 8.15 gate

Source: own work of the independent reviewer. Review file: `review/2026-12-16-review-batch-35.md`. Range `95a3a5d..7e1ec65` (tracks Q10 and N10). Read only; no build, Lean, sbt, scala-cli or difftest run.

## Verdicts

- `std.Queue.twinSeq.finite` (proven, new): FAITHFUL. `twinSeqFinite` = `twinSeq` with `twinPairs` cut to its first two pairs; no hypothesis added. The proof is the first two cases of `twinSeqOrdinary_proven`, which never used the bound. Closes review 34 N1.
- `core.IO.guaranteeCase.finalizerErrorKeepsPrimary` (refuted, CE-0160, new): FAITHFUL. `Model/Bracket.lean` (not changed) calls the user finalizer inside the `gcOnError` handler closure and passes a throw through (`andThen`), as `IO.scala:527` with `onError` (`:605-606`). Exact outcome sets by `decide +kernel`. Closes review 34 N5.
- `std.Hotswap.swapReturnsOwn` (CE-0149, fixed twin variant 51): stays FAITHFUL. Variant 51 = `v3.6.4` `Hotswap.scala:131-139` on the `Option` state; variant 0 unchanged. Closes review 34 N3.

## Facts checked (Scala, `git show`)

- v3.7.1 `IO.scala:305-326` (`IO#bracket` Scaladoc): sentence `:305-306` "in case both the `release` function and the `use` function throws, the error raised by `release` gets signaled"; example `:322-325`: `foo` raised, `bar` "reported on a side-channel", like Java try-with-resources. The block contradicts itself. Not cited by CE-0160 (review note N1).
- v3.7.1 `IO.scala:464`, `:575`: "Any exceptions thrown within the function will be caught and sequenced into the `IO`" (`flatMap`, `map`).
- v3.7.1 `IO.scala:496-501` (`guarantee`), `:523-530` (`guaranteeCase`), `:594-606` (`onError`), `:967-972` (`reportError`).
- `40a7dde791` (2024-08-22, first tag `v3.6.0-RC1`): "if the onError callback raises any error, We'll report that error and then re-raise the original error". `4764d05e48`: "Use reportError when applicable".
- v3.7.1 `MonadCancel.scala:365-372` (kernel default `guaranteeCase`), `:600-609` (`Uncancelable`: `uncancelable(body) = body(IdPoll)`); `SyncIO.scala:593` (`syncForSyncIO … with MonadCancel.Uncancelable`, no `guaranteeCase` override).
- `8925a34577` (2020-12-26): "Added configurable root scope for MonadCancel".
- v3.7.1 `QueueSource.scala:61-63`, `Queue.scala:700-701`: both `tryTakeN` call `assertMaxNPositive` first (R1).
- v3.6.4 `Hotswap.scala:131-139` (`swap`, one lock section, `.as(r)` inside); v3.7.1 `NonEmptyHotswap.scala:121-129`, `Hotswap.scala:109-113`.
- Issue #1494 (read): "e1 is raised, e2 is side-channel reported", consistent with try-with-resources.
- Duplicate queries (read only, 0 results each): "release error signaled", "guaranteeCase exception thrown", "finalizer throw instead of raiseError", "bracket release throws original error lost", "onError throw handler", "NOTE on error handling bracket", "bracket scaladoc release error", "suppressed exception bracket".
- Registry recount: 133 entries, 11 proven, 29 refuted, 93 open (`Registry.lean` 112: 2/22/88; `RegistryHeavy.lean` 21: 9/7/5).
- Inventory (CSV diff): 3255 rows, status counts unchanged (1863 excluded, 1305 todo, 87 modelled); 17 rows list a new entry.
- CI (`gh run list`): CI on `7e1ec65` pending, on `dfeefc7` in progress, on `95a3a5d` and `aaa754e` cancelled; paranoid-heavy on `277680e` in progress. Review 34 C1 and C2 not met yet.

## Gate

Batch 8.15: PASS on C1 (CI green on `7e1ec65` or later with the heavy audit of `QueueTwinSeqFinite`, `HotswapSwapOwnFixed` and its runs, the review 33–34 modules, and the light `FinalizerThrowRaise` module) and C2 (both paranoid workflows on a commit with `7e1ec65`; the three QUESTIONS.md Q7 pairs do not block if they are the only red jobs and every new or changed module is green on all six kernels).

## Notes for the next batch

- N1: CE-0160 should cite `IO.scala:305-326` both ways (example for, first sentence against).
- N2: `core.IO.bracketCase` is in the `rows` of the CE-0160 entry, but the statement runs only `guaranteeCaseIO`; add a `bracketCaseIO` case or drop the row.
- N3: `CanceledProg` separates the N5 A4 class; revisit before any proof of a fixed twin.
- N5: no open row is in reach of the Q6–Q9 tools in one track; plan the harness-generic core as a multi-track job, or pick a row outside the Queue tools.

## Lessons

- Read the whole Scaladoc block of a sibling method before filing an error-semantics bug. An old sentence can contradict the example below it; quote both in the record.
- A hypothesis that is not documented is acceptable on a refuted row when it only removes a different defect class: the statement gets weaker, so the refutation gets stronger. It must be revisited before a proof.
- "IO and kernel agree" alone does not decide filing. The deciding point is an explicit promise for the exact path (here `reportError`, 2024) that the observed behaviour bypasses.
