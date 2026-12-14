# Phase 8 batch 8.1, track E: search over the open entries and three candidates (2026-12-14)

> Sources: Cats Effect v3.7.1 source (`IOFiber.scala`, `IOSuite.scala`, `MonadCancel.scala`), the Lean model, the search tools in `tools/`, reproducers `reproducers/CE-0140`, `reproducers/CE-0141`, read-only `gh search` on typelevel/cats-effect
> Raw: [Phase 8 track E notes](../../raw/project-decisions/2026-12-14-phase8-track-e-notes.md)

## Overview

Track E of Phase 8 batch 8.1 (decision 73) did two things:

1. **Search.** Each open registry entry (94: 89 in `Registry.lean`, 5 in `RegistryHeavy.lean`) was searched with its random-schedule tool at larger bounds and new seeds than the owning track used. Five areas had no tool; four new tools cover them (`latchsmoke`, `memosmoke`, `bracketsmoke`, `lawsmoke`).
2. **Candidates.** The three Phase 8 candidates of decisions 11, 19 and 24/25 were stated, smoke-tested on the model and on the real library, and settled.

Result: two new bugs, **CE-0140** (medium) and **CE-0141** (low). Candidate (b) is deliberate. The search found no new violation (see the table).

## Candidates

### (a) `poll` applied in a finalizer (decision 11): CE-0140, refuted

- IOFiber gives a `poll` the mask id `masks + 1`. `prepareFiberForCancelation` masks with `masks += 1`, so the finalizers of an outermost region run with the same counter value as that region's `poll`.
- A finalizer that applies that `poll` unmasks the finalizing fiber. The run loop then calls `prepareFiberForCancelation(null)` again: it drops the current and every remaining finalizer and ends the fiber without the canceler's callback. An outside `cancel` never returns.
- Refuted: `core.IO.guarantee.finalizerOnce`, `core.IO.bracket.releaseOnce` (`Proofs/Phase8/PollInFinalizer.lean`, kernel runs). Fixed twin: `specMaskModel` (fresh ids) meets both claims (`Proofs/Phase8/PollInFinalizerFixed.lean`, TwinChecks; `test/Phase8/PollInFinalizerTwin.lean` on exact sets).
- Ordinary inputs (user code never applies a `poll`): new open entries `core.IO.guarantee.finalizerOnce.noPoll`, `core.IO.bracket.releaseOnce.noPoll` (`Props/Phase8/PollInFinalizer.lean`). `bracketsmoke nopoll`: 0 violations; `bracketsmoke poll` finds CE-0140 again (sensitivity).
- Not intended: the Scaladoc lists "polling in the wrong order" as a no-op; issue #681 says a `poll` inside `onCancel` is a no-op.

### (b) masked-end `Succeeded` (decisions 19/20): deliberate

- `IO.uncancelable(_ => IO.canceled.onCancel(IO.unit))` in a fiber ends `Succeeded(())`. IOSuite asserts this (`IOSuite.scala:1307-1312`); a following `flatMap` makes it `Canceled` (`:1192-1195`). PureConc gives `Canceled`: a PureConc divergence.
- The model gives the same exact sets (`test/Phase8/MaskedEndSucceeded.lean`, three `#guard`s).
- Recorded in [Semantics](../cats-effect/semantics.md) as "do not report".

### (c) `racePair` loser report twin (decisions 24/25): CE-0141, refuted

- `IOFiber.done` reports an `Errored` outcome that no callback received. A `start` fiber has no callback; both `racePair` fibers keep the race callback. So an unhandled failure of the loser is never reported; the same failure of an unjoined `start` fiber is.
- Statement `racePairLoserReported` (`Props/Phase8/RacePairReport.lean`), refuted in `Proofs/Phase8/RacePairReport.lean` (heavy: 158 s, 13.7 GB; the exact `racePair` outcome set has 430 states).
- Fixed twin: argued, not kernel-checked (the fix changes `Model/Step.lean`). Reviewer flag.
- Low priority; `maybe_intended: possible` (the reporting is best effort, issue #3151).

## Search

TABLE

## Gaps

GAPS

## Gotchas

- A kernel `decide` over an exact outcome set grows fast with `cede`s: the first CE-0141 witness (`cede >> raise`, a 3-`cede` continuation) went over 25 GB. A failing effect with no `cede` gave 430 states.
- `rw [h] at thm` fails when `thm` is a global theorem ("expected single reference to variable"): copy it first (`have hr := thm`).
- A `variable` cannot follow a doc comment (`/-- -/`); use a plain comment.
- `match` on many `Nat` literals with a recursive call can hit `maxRecDepth` in a compiled tool; an `if` chain avoids it.
- `pkill -f <pattern>` can match the calling shell; kill only known PIDs.

## See Also

- [Project plan](project-plan.md)
- [Semantics of Cats Effect 3](../cats-effect/semantics.md)
- [Phase 7 batch 7.4 gate report](phase7-batch4-gate-report.md)
- [Registry and audit](registry-and-audit.md)
