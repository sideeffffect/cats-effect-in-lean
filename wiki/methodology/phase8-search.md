# Phase 8 batch 8.1, track E: search over the open entries and three candidates (2026-12-14)

> Sources: Cats Effect v3.7.1 source (`IOFiber.scala`, `IOSuite.scala`, `MonadCancel.scala`), the Lean model, the search tools in `tools/`, reproducers `reproducers/CE-0140`, `reproducers/CE-0141`, read-only `gh search` on typelevel/cats-effect
> Raw: [Phase 8 track E notes](../../raw/project-decisions/2026-12-14-phase8-track-e-notes.md), [review batch 21 notes](../../raw/project-decisions/2026-12-14-review-batch-21-notes.md)

## Overview

Track E of Phase 8 batch 8.1 (decision 73) did two things:

1. **Search.** Each open registry entry (94: 89 in `Registry.lean`, 5 in `RegistryHeavy.lean`) was searched with its random-schedule tool with new seeds; most rows also used larger bounds than the owning track, but `qsmoke` and `dqsmoke` used smaller per-seed bounds (a server restart; review batch 21). Five areas had no tool; four new tools cover them (`latchsmoke`, `memosmoke`, `bracketsmoke`, `lawsmoke`).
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
- Low priority; `maybe_intended: possible` (the reporting is best effort; issue #3151, closed 2022-09-24, made it configurable). Review batch 21: the report feature (`1b503eeda7`, "unhandled error reporting for orphan fibers") targets fibers with no listener, and a race loser has one; this leans toward "likely intended".

## Search

All 94 open entries (89 in `Registry.lean`, 5 in `RegistryHeavy.lean`) on 2026-12-14. "Owner" = the bound of the owning track (from the wiki and registry notes). Each tool checks the decidable hypotheses per input; a run counts only when they hold. Logs: `/tmp` of the session (not kept); the numbers below are copied from them.

| Entries (count) | Tool | Owner bound | This search (runs, seeds) | Result |
|---|---|---|---|---|
| `core.IO.race.combNoLeak`, `combCanceledNoLeak`, `timeout.noLeak`, `raceOutcome.isWinnerOutcome` (4) | `leaksmoke` | 200 (140,400 runs) | 4000 × 2 seeds (1001, 50001): 2 × 2,808,000 runs | 0 violations; wrong function breaks 4000/4000 |
| `core.IO.parTraverseN.*` (8) | `ptsmoke` | 100 (55,980 runs) | 300 (seed 1001) + 150 (seed 5001): 186,432 + 93,216 stopped runs | 0 violations; 8 wrong functions break |
| `std.Queue.*` (14) | `qsmoke` | 600 × 20 (seed 11), 1500 × 30 (seed 7) | 600 × 30 (seed 101, pre-merge mirror), 300 × 30 (seed 202, merged mirror with `tryTakeN`): 90,000 + 45,000 stopped runs | 0 violations |
| `std.Semaphore.*`, `std.Mutex.*` (9) | `semsmoke` | 40 (13,920 runs) | 100 (seed 1001): 34,800 stopped runs | 0 violations; statement 6 no counterexample; 8 wrong functions break |
| `std.CountDownLatch.*` (5), `std.CyclicBarrier.*` (6) | `latchsmoke` (new) | test file: 1,500 runs (600/800 for the shapes) | 30,000 (base 0) + 15,000 (base 1,000,000), v3.7.1 only | 0 violations; 0 hypothesis failures; 10,993 blocked and 2,625 canceled-removal runs reached |
| `std.Supervisor.*` (7) | `supsmoke` | 100 | 6000 (base 1000), v3.7.1 only | 0 violations (5,191 done, 335 blocked) |
| `std.Dispatcher.*` open (6) | `dispsmoke` | 30 | 1000 (base 1000), v3.7.1 + twins 31/32 | 0 violations of the open entries; CE-0090/CE-0091 again (fixed twins 0) |
| `std.AtomicCell.*` (4) | `acsmoke` | 100 | 1000 (seeds 1–3 + 10b, b = 1) v3.7.1 only; 200 (b = 7) with variants and `acTwin` | 0 violations; `acTwin` FIFO 200/200 equal (printed only) |
| `std.Dequeue.*` (7), `std.PQueue.*` (5) | `dqsmoke` | 3 × 6000 cases | 3000 (seed 101) + 1500 (seed 202) cases × 10 runs: 67,360 + 33,600 stopped runs | 0 failures; CE-0120 (`atFront`), CE-0121 (`noLoss` with `tryTake*N`) again |
| `std.Hotswap.*` (5, heavy registry) | `hssmoke` | 200 | 400 (base 1000), v3.7.1 only | 0 violations of the open entries; statement 4 = CE-0100 (29 runs) |
| `core.IO.memoize.getsAgree`, `atMostOnce` (2) | `memosmoke` (new) | 9 `fa` × 400 schedules | 9 `fa` × 40,000 (len 150) + 9 × 20,000 (len 400, base 1,000,000) | 0 violations; counter ≤ 1; stuck only CE-0030 `fa`; fixed twin never stuck |
| `core.IO.guarantee.finalizerOnce.noPoll`, `core.IO.bracket.releaseOnce.noPoll` (2, new) | `bracketsmoke` (new) | 18 + 12 fixed inputs (exact sets) | 200,000 random runs (`nopoll`; 847 distinct inputs, the rest is schedule variety) | 0 violations; wrong functions break 1,727 runs; `poll` mode finds CE-0140 |
| `laws.MonadCancelLaws.onCancelAssociatesOverUncancelableBoundary.IO`, `uncancelablePollIsIdentity.IO` (2) | `lawsmoke` (new) | 11 `fa` (law 1); n = 0..9 (law 2) | exact sets of random closed programs: 2000 (depth 3) + 800 (depth 4) per law | 0 differences (law 1: 1970 + 764 equal, 30 + 36 inconclusive; law 2: 1975 + 764 equal, 25 + 36 inconclusive); wrong function `uncancelable(_ => fa)` vs `fa` differs in 41 + 18 samples |
| `core.SyncIO.runLoop.Error.fatalTwin.nonFatal`, `core.IO.bracketFull.kernelDefaultTwin.pureUse`, `laws.MonadCancelLaws.guaranteeIsGuaranteeCase.IO`, `kernel.Resource.*` (3), `std.MapRef.seqSpec`, `std.MapRef.noLostUpdate` (8) | none | owner smoke tests (see the registry notes) | not searched | gap (below) |

Total 94 = 4 + 8 + 14 + 9 + 11 + 7 + 6 + 4 + 12 + 5 + 2 + 2 + 2 + 8.


## Gaps

- 8 entries have no random-search tool: SyncIO `fatalTwin` (a free error code, settled by argument), `bracketFull` pureUse and `guaranteeIsGuaranteeCase` (`EqvP` twins with the `Bracket.LibEnv` hypotheses), the three `Resource` entries (`test/Phase6/ResourceSmoke.lean`, 900 schedules), and the two `MapRef` entries (`#eval` only). A tool in the style of `lawsmoke` (exact sets of random programs) fits the `EqvP` ones; MapRef needs a script generator.
- `qsmoke` seed 101 ran the pre-merge binary (the Queue mirror without the `tryTakeN` loop of track F, batch 20 C6). Seed 202 ran after the merge. No effect on the result: `qsmoke` and the `std.Queue.*` open entries have no `tryTakeN` op (review batch 21).
- The `v0` runs skip the wrong-function variants (the owner runs cover them). `bracketsmoke` and `lawsmoke` print their own sensitivity checks. `latchsmoke` has wrong functions, but both search runs used `v0`, so they printed none. `memosmoke` has no wrong function for `getsAgree`/`atMostOnce` (it prints the CE-0030 stuck count and the fixed-twin count). Review batch 21, C4.
- `UserNoPoll` of the `*.noPoll` entries excludes every applied `poll` in user code, also in a body; the class "poll in a body, never in a finalizer" has no search yet (review batch 21, C5).
- `lawsmoke` counts a sample "inconclusive" when an outcome set exceeds 3000 states (1–5 %).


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
- [Review batch 21](../../review/2026-12-14-review-batch-21.md): batch 8.1 gate, 10/10 FAITHFUL, PASS on C1 (CI)
- [Registry and audit](registry-and-audit.md)
- [Phase 8 proofs (track P)](phase8-proofs.md): batch 8.2 ranking of the open entries; `tryHandoff` proven
