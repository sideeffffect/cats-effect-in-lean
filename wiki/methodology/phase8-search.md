# Phase 8 search: batch 8.1 track E (open entries, three candidates), batch 8.2 track G (follow-ups, gap search), batch 8.3 track R (search repair), batch 8.6 track N to batch 8.17 track N12 (new candidates) (2026-12-16)

> Sources: Cats Effect v3.7.1 source (`IOFiber.scala`, `IOSuite.scala`, `MonadCancel.scala`), the Lean model, the search tools in `tools/`, reproducers `reproducers/CE-0140`, `reproducers/CE-0141`, read-only `gh search` on typelevel/cats-effect
> Raw: [Track N12 notes](../../raw/project-decisions/2026-12-16-phase8-track-n12-notes.md), [Review batch 36 notes](../../raw/project-decisions/2026-12-16-review-batch-36-notes.md), [Track N11 notes](../../raw/project-decisions/2026-12-16-phase8-track-n11-notes.md), [Review batch 35 notes](../../raw/project-decisions/2026-12-16-review-batch-35-notes.md), [Track N10 notes](../../raw/project-decisions/2026-12-16-phase8-track-n10-notes.md), [Review batch 34 notes](../../raw/project-decisions/2026-12-16-review-batch-34-notes.md), [Phase 8 track N9 notes](../../raw/project-decisions/2026-12-16-phase8-track-n9-notes.md), [Review batch 33 notes](../../raw/project-decisions/2026-12-16-review-batch-33-notes.md), [Phase 8 track N8 notes](../../raw/project-decisions/2026-12-16-phase8-track-n8-notes.md), [Review batch 32 notes](../../raw/project-decisions/2026-12-16-review-batch-32-notes.md), [Phase 8 track N7 notes](../../raw/project-decisions/2026-12-16-phase8-track-n7-notes.md), [Review batch 31 notes](../../raw/project-decisions/2026-12-16-review-batch-31-notes.md), [Review batch 30 notes](../../raw/project-decisions/2026-12-15-review-batch-30-notes.md), [Review batch 29 notes](../../raw/project-decisions/2026-12-15-review-batch-29-notes.md), [Review batch 28 notes](../../raw/project-decisions/2026-12-15-review-batch-28-notes.md), [Review batch 27 notes](../../raw/project-decisions/2026-12-15-review-batch-27-notes.md), [review batch 23 notes](../../raw/project-decisions/2026-12-14-review-batch-23-notes.md), [Phase 8 track E notes](../../raw/project-decisions/2026-12-14-phase8-track-e-notes.md), [review batch 21 notes](../../raw/project-decisions/2026-12-14-review-batch-21-notes.md), [Phase 8 track G notes](../../raw/project-decisions/2026-12-14-phase8-track-g-notes.md), [Phase 8 track G tool logs](../../raw/project-decisions/2026-12-14-phase8-track-g-logs.md), [review batch 22 notes](../../raw/project-decisions/2026-12-14-review-batch-22-notes.md), [Phase 8 track R notes](../../raw/project-decisions/2026-12-14-phase8-track-r-notes.md), [Phase 8 track R logs](../../raw/project-decisions/2026-12-14-phase8-track-r-logs.md)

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
- Fixed twin: kernel-checked since batch 8.2 (`Proofs/Phase8/RacePairReportFixed.lean`, a scheduler wrapper; track G, C3 below). Review batch 22: a faithful fixed twin.
- Low priority; `maybe_intended: Likely` (since batch 8.2): the report feature (`1b503eeda7`, "unhandled error reporting for orphan fibers") targets fibers with no listener, and a race loser has one; the reporting is best effort (issue #3151, closed 2022-09-24, made it configurable).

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
| `core.IO.guarantee.finalizerOnce.noPoll`, `core.IO.bracket.releaseOnce.noPoll` (2, new) | `bracketsmoke` (new) | 18 + 12 fixed inputs (exact sets) | 200,000 random runs (`nopoll`; input space 847, drawn 484: for `bracket` only 3 of 6 acquires, review batch 22; the rest is schedule variety) | 0 violations; wrong functions break 1,727 runs; `poll` mode finds CE-0140 |
| `laws.MonadCancelLaws.onCancelAssociatesOverUncancelableBoundary.IO`, `uncancelablePollIsIdentity.IO` (2) | `lawsmoke` (new) | 11 `fa` (law 1); n = 0..9 (law 2) | exact sets of random closed programs: 2000 (depth 3) + 800 (depth 4) per law | 0 differences (law 1: 1970 + 764 equal, 30 + 36 inconclusive; law 2: 1975 + 764 equal, 25 + 36 inconclusive); wrong function `uncancelable(_ => fa)` vs `fa` differs in 41 + 18 samples |
| `core.SyncIO.runLoop.Error.fatalTwin.nonFatal`, `core.IO.bracketFull.kernelDefaultTwin.pureUse`, `laws.MonadCancelLaws.guaranteeIsGuaranteeCase.IO`, `kernel.Resource.*` (3), `std.MapRef.seqSpec`, `std.MapRef.noLostUpdate` (8) | none | owner smoke tests (see the registry notes) | not searched | gap (below) |

Total 94 = 4 + 8 + 14 + 9 + 11 + 7 + 6 + 4 + 12 + 5 + 2 + 2 + 2 + 8.


## Gaps

- (Closed by track G, below.) 8 entries had no random-search tool: SyncIO `fatalTwin` (a free error code, settled by argument), `bracketFull` pureUse and `guaranteeIsGuaranteeCase` (`EqvP` twins with the `Bracket.LibEnv` hypotheses), the three `Resource` entries (`test/Phase6/ResourceSmoke.lean`, 900 schedules), and the two `MapRef` entries (`#eval` only). A tool in the style of `lawsmoke` (exact sets of random programs) fits the `EqvP` ones; MapRef needs a script generator.
- `qsmoke` seed 101 ran the pre-merge binary (the Queue mirror without the `tryTakeN` loop of track F, batch 20 C6). Seed 202 ran after the merge. No effect on the result: `qsmoke` and the `std.Queue.*` open entries have no `tryTakeN` op (review batch 21).
- (Closed by track G, below.) The `v0` runs skip the wrong-function variants (the owner runs cover them). `bracketsmoke` and `lawsmoke` print their own sensitivity checks. `latchsmoke` has wrong functions, but both search runs used `v0`, so they printed none. `memosmoke` has no wrong function for `getsAgree`/`atMostOnce` (it prints the CE-0030 stuck count and the fixed-twin count). Review batch 21, C4.
- (Closed by track G, below.) `UserNoPoll` of the `*.noPoll` entries excludes every applied `poll` in user code, also in a body; the class "poll in a body, never in a finalizer" had no search (review batch 21, C5).
- `lawsmoke` counts a sample "inconclusive" when an outcome set exceeds 3000 states (1–5 %).


## Batch 8.2, track G: review batch 21 conditions C2–C5

- **C2 (CE-0141 record).** Checked with read-only `gh` and the local checkout: issue #3151 is closed (2022-09-24), title "Allow configuration of unhandled fiber error messages"; it led to `reportUnhandledFiberErrors` (`d4945c6a71`, PR #3165). The report feature is commit `1b503eeda7` (2022-03-03, "Implemented unhandled error reporting for orphan fibers"). A race loser has a listener (the race callback), so it is not an orphan. `maybe_intended` is now "Likely". The `files` comment quotes the real code `!callbacks(oc)`. The `registry` value of the record was not valid YAML (an unquoted `: `); now quoted.
- **C3 (CE-0141 fixed twin).** `Proofs/Phase8/RacePairReportFixed.lean` (lean_lib `TwinChecks`, in `scripts/check_twin_checks.sh`). `Model/Step.lean` is not changed: the twin is a fixed scheduler step (see [Scheduler model](../cats-effect/scheduler-model.md), "Fixed twins as scheduler wrappers"). Kernel checks: the fixed step reports `E7` on the refuting input; v3.7.1 does not on the same schedule; the `start` side does not change; a succeeding loser is never reported (93 schedules; guard against "always report"); a joined failed loser can end with no report. Build: 10 s, 0.8 GB. `scripts/check_heavy_module.sh --lib TwinChecks` passes (sandbox, axioms, `leanchecker`).
- **C4 (sensitivity).** `latchsmoke 1500 2000000` (no `v0`): 0 violations; wrong functions: CDL v1 148, v2 251, v3 231, v8 829, v5 1500; CB v1 623, v4 583, v2 5, race v3 38, v5 1386, v6 1001 (all > 0). `memosmoke` now has the wrong function of `test/Phase6/MemoizeSmoke.lean` (`get := fa`, no cache, closure namespace 33 as in that file) on the same random schedules: `memosmoke 5000 2000000 150`: 0 violations of the real `memoize`; the wrong function breaks `getsAgree` in 5000 of 5000 runs (`fa = IO.ref(0)`) and gives counter 2 (`atMostOnce`). The tool exits 2 if the wrong function is not detected.
- **C5 (`*.noPoll`).** `bracketsmoke` mode `bodypoll`: the body (`use`/`fa`) comes from pool 1..11 and 14 (14 applies a `poll` in its own body), the finalizer from 1..11 (no `poll`). `bracketsmoke 100000 3000000 bodypoll`: 100,000 runs, all done, 528 distinct inputs, 0 violations; the harness wrong functions (`g = 2` no release, `g = 3` no finalizer) break 679 of the 10,000 checked runs. Both `*.noPoll` registry notes and the `Props/Phase8/PollInFinalizer.lean` doc comment now say that the class excludes every applied `poll`, also in a body.

## Batch 8.2, track G: search of the 8 gap entries

Five new tools; each one shows that it detects a deliberately broken variant (exit code 2 if not).

| Entry | Tool | Owner bound | This search | Result |
|---|---|---|---|---|
| `core.SyncIO.runLoop.Error.fatalTwin.nonFatal` | `fatalsmoke` (new) | kernel proof for code 0 (`v371_nonFatal`) | codes 0..99,999 and 4,294,967,000..4,294,976,999, kinds `nonFatal`, `interrupted` (220,000 errors) | the 10 hypotheses of `stepIdentity_of_check` hold for every code (the `v371_nonFatal` proof term works for each); wrong function: kind `fatal` fails for all 110,000 codes |
| `laws.MonadCancelLaws.guaranteeIsGuaranteeCase.IO` | `twinsmoke` (new) | 14 pairs (exact sets) | 800 random `fa` trees and finalizers (100 depth 3 base 0, 300 depth 3 base 1000, 400 depth 2 base 5000), exact sets, bound 3000 | 763 equal, 0 different, 37 inconclusive; wrong function "finalizer `_ => unit`" (every 10th sample): 45 different of 80 |
| `core.IO.bracketFull.kernelDefaultTwin.pureUse` | `twinsmoke` (new) | 4 `use` functions | 800 random programs with pure `use` (100 depth 3 base 0, 300 depth 3 base 1000, 400 depth 2 base 5000), exact sets, bound 3000 | 737 equal, 0 different, 63 inconclusive; wrong function "use throws" (every 10th sample): 7 different of 80 |
| `kernel.Resource.use.releaseOnce` | `ressmoke` (new) | 3 × 4 × 2 inputs × 900 schedules | 20,000 runs (base 5,000,000), 242 of 242 inputs (11-entry table), one random schedule each | 0 violations, all done; wrong function "use without release" breaks 1,677 of 2,000 |
| `kernel.Resource.flatMap.releaseOrder` | `ressmoke` | 24 configurations × 900 schedules | the same 20,000 runs | 0 violations; wrong function "FIFO order" breaks 1,000 of 2,000 |
| `kernel.Resource.eval.preservesCancelable` | `ressmoke` | 4 programs (exact sets) | 1000 random closed `fa` trees (depth 3, base 5,000,000), exact sets, bound 3000 | premise true in 187 samples, the implication holds in all 187; 800 premise false, 13 inconclusive; wrong function "over-masking `Eval`" breaks all 187 |
| `std.MapRef.seqSpec` | `mrsmoke` (new) | `#eval` and 9 kernel witnesses (one 33-operation script) | 30,000 random inputs (base 7,000,000): 25,986 in the domain, scripts of 1..12 operations, one random schedule each | 0 violations, all stopped; wrong variants `vcode i w` break 4,234 of 5,242 |
| `std.MapRef.noLostUpdate` | `mrsmoke` | 2 kernel witnesses (5 fibers) | 30,000 random inputs (base 7,000,000): factory, shard count 1..3, 1..5 increment uses, joins/cancels/cedes in random order, one random schedule each | 0 violations, all stopped; wrong function variant 150 breaks 51 of 30,000 |

No hit: no new refutation, no new bug record (CE-0142..CE-0149 unused).

Limits:

- `twinsmoke` and `ressmoke` part 3 compare exact outcome sets up to 3000 states; a sample over the bound is "inconclusive" (not counted as equal).
- `ressmoke` parts 1/2 and `bracketsmoke` have small input spaces (242 and 924 inputs); most variety is in the schedules. `bracketsmoke bodypoll` drew 528 of the 924 (44 of the 77 inputs with a `poll` in the body); see the LCG limits below. After the track R fix: 924 of 924.
- **LCG limits (review batch 22).** The generator `next x = (x * 1103515245 + 12345) % 2^31` has low bits with period `2^k`. (1) `sched` in `bracketsmoke`, `latchsmoke`, `memosmoke`, `supsmoke`, `hssmoke`, `ressmoke`, `mrsmoke` preempts when `x % 4 == 0`: this is exactly every fourth choice, so there are only 4 preemption patterns (the phase), not "probability 1/4". Schedules with no preemption or with an isolated preemption are never drawn. (2) `bracketsmoke` `inp` draws `g = r % 2`, then the acquire `next(r) % 6`: for `bracket` (`g = 0`) the acquire index is always odd, so `pure(5)`, `error(9)` and `sleep(2) >> …` are never drawn (batches 8.1 and 8.2). The wrong functions are still detected, so the searches are not vacuous, but they are smaller than stated. Fix: take values from bits 3 and up (`(x / 8) % m`, as `Gen.rand` in `twinsmoke`/`lawsmoke`/`mrsmoke` does). Review batch 22, C2 and C3. **Fixed in batch 8.3, track R (section above).**
- **`dispsmoke` draws (review batch 23).** `dispsmoke` was not repaired by track R and has the same low-bit defect. The LCG parity flips at every step, so `aw = !par` in every input, and `n = 1` in every input (a parallel dispatcher with 2 workers is never drawn). The preemption draw `x % 6 == 0` fires only at one index parity per schedule (127 preemption patterns of the first 12 choices over 5000 seeds). So the 1000-run search of the 6 open `std.Dispatcher.*` entries covers half of the `(par, aw)` space and only `n = 1`. Review batch 23, C3. **Fixed in batch 8.4, track S (section below).**
- `hssmoke` inputs read bits 4 and up (`x / 16`): the 8 user programs use bits 4–6, so the 9 programs of one input depend on `x0 mod 128` (128 distinct 9-tuples; pairs almost all drawn). Weak, not a hole (review batch 23, N5). **Fixed in batch 8.4, track S.**
- The `twinsmoke` pureUse "wrong function" (a `use` that throws, the CE-0005 input) is an input outside `PureFn` on the unchanged mirror, not a broken `bracketFull`; it shows that the comparison sees a difference (7 of 80).
- `fatalsmoke` checks codes one at a time; it is not a proof for all codes. The proof needs a lemma that runs do not depend on the error code (registry note).
- `mrsmoke` variant 150 ("read and write in two steps") breaks `noLostUpdate` only in a few runs: a lost update needs two updates of the same key in a narrow window.

## Batch 8.3, track R: repaired random draws (review batch 22, C2 and C3)

Fixes (decision 76):

- `sched` of the 7 tools: `preempt` when `(x / 65536) % 4 == 0` (bits 16–17), `pick ((x / 262144) % k)` (bits 18 and up). Each tool prints `schedCheck 5000` first and exits 3 if the draw is weak (fewer than 500 patterns, or no seed without preemption). Result: 1278–1382 distinct preemption patterns in the first 12 choices over 5000 seeds (old: 4); 145–184 seeds with no preemption in them (old: 0; about 158 expected for 1/4). A Python replay of the old draw gives 4 and 0.
- `bracketsmoke` `inp`: all values from `r / 65536`. The tool prints the inputs drawn per acquire and exits 3 if an acquire is never drawn.
- Same defect class, also fixed: the input draws of `latchsmoke` and `supsmoke` (consecutive low-bit draws were coupled, for example the two list lengths of `latchsmoke`).
- New modes: `supsmoke n b find` (violating seeds with input and failing part), `hssmoke n b var v…` (named battery variants only).

| Tool | Rerun (new seeds) | Result |
|---|---|---|
| `bracketsmoke` | `200000 11000000 nopoll`; wider `1000000 12000000 nopoll` | 847 of 847 inputs; each acquire 121 of 121 inputs, about 16,670 (83,300) runs; 0 violations; wrong functions 3,221 of 20,000 (15,979 of 100,000) |
| `bracketsmoke` | `100000 11500000 bodypoll` | 924 of 924 inputs (77 of 77 with a body `poll`); 0 violations; 1,552 breaks |
| `latchsmoke` | `15000 11000000` (wrong functions on); wider `30000 12000000 v0` | 0 violations, 0 hypothesis failures; every wrong function breaks |
| `memosmoke` | `40000 11000000 150`, `20000 11500000 400` | 0 violations, counter ≤ 1; `get := fa` breaks every run |
| `supsmoke` | `6000 11000000 v0`; variants `200 11000000` | **statement 2 (`closedNoRun`): 13 violations, a harness defect (below)**; statements 1, 3–7: 0; 755 blocked (old 335); every variant breaks |
| `hssmoke` | `400 11000000 v0`; variants `20 11000000`, `200 0 var 11 19` | 0 violations of the open entries (CE-0100 in 34 runs); fixed twin 0; variants 11 and 19 (no lock in `get`/`getOpt`) do not break `leaseSafe` in 200 runs (0 and 0; the old schedules: 0 and 1, so the smoke was never sensitive to them); the kernel battery breaks them |
| `ressmoke` | `20000 11000000 1000 3` | 242 of 242 inputs; 0 violations; wrong functions 1,211 and 1,044 of 2,000; part 3: 163 of 163 hold |
| `mrsmoke` | `30000 11000000`; wider `60000 12000000` | 0 violations; variant 150 breaks 625 of 30,000 (old 51), 1,352 of 60,000 |

**`std.Supervisor.closedNoRun` (statement defect, no bug).** All 13 violations have `checkRestart = Some(_ => true)`, and the parent of the violating child restarted. A restart runs all of `fa` again (`SV:194-221`). The harness `fa` of a parent contains `supervise(child j)`, so the cells `runs j` and `rejected j` count different calls: the call that raised after the close started nothing; the first call had started child `j`. Cats Effect keeps the promise. The entry stays `open`; restatement with per-call identity is proposed for review. Details: [Supervisor model](../cats-effect/supervisor-model.md). No new bug record (CE-0142..CE-0149 unused).

## Batch 8.4, track S: review batch 23 C2 and C3, `hssmoke` draw

Notes: [track S notes](../../raw/project-decisions/2026-12-15-phase8-track-s-notes.md), [logs](../../raw/project-decisions/2026-12-15-phase8-track-s-logs.md).

- **C2.** `std.Supervisor.closedNoRun` part 1 has one key per `supervise` call (keyed program `progK`, see [Supervisor model](../cats-effect/supervisor-model.md)). Kernel: witness, accepted-call witness, `closedNoRun_v9`. Still `open`; HOLLOW until the next review judges it.
- **C3.** `dispsmoke`: all draws from `x / 65536`, golden-ratio seed multiplier, printed coverage check (exit 3 if weak), exit 1 on a violation of an open entry or a twin.
- **`hssmoke`.** `gen` reads `x / 65536`, golden-ratio seed multiplier, printed input check (exit 3 if weak).

| Tool | Run | Result |
|---|---|---|
| `supsmoke` | `6000 11000000 v0` | keyed `closedNoRun`: 0 violations; all 7 statements 0, 0 hypothesis failures, 4,903 done, 755 blocked; old per-index form: 13 (the 13 track R seeds; on each, the keyed form holds) |
| `dispsmoke` | `1000 13000000 v0` | every `(par, aw, n)` triple drawn; 781 preemption patterns, 575 seeds without preemption, 1188 with two in a row (old 127, 0); open entries 0 violations, 0 hypothesis failures; CE-0091 415, CE-0090 407; twins 31/32: 0 |
| `dispsmoke` | `100 13000000` (variants) | every wrong variant breaks, except `closedRejects` v15 (runs block; kernel break) |
| `hssmoke` | `400 13000000 v0` | 3000 of 3000 distinct user-program 9-tuples (old 128); 0 violations of the open entries; CE-0100 in 15 runs |
| `hssmoke` | `200 13000000 var 11 19` | `leaseSafe`: variant 11 0 of 200 (still not detected), variant 19 1 of 200 (old 0) |

No new bug: CE-0142..CE-0149 unused.

## Batch 8.6, track N: new candidates in modelled areas (2026-12-15)

Phase 8 step 1 for modelled areas: promised behaviours with no registry entry. Sources in order: (a) twins, (b) undisputed invariants, (c) Scaladoc read in context. Raw: [track N notes](../../raw/project-decisions/2026-12-15-phase8-track-n-notes.md).

| # | Candidate (source) | Value / feasibility | Outcome |
|---|---|---|---|
| N1 | `parTraverseN`: when the root completes, every started worker is finished (twin of `parTraverseN_`, `parTraverse` and of the cancel path; `K/GC:145-249`, `K/GC:263-337`; commit `a127f71f5b`) | high / high | **refuted, CE-0142** (`core.IO.parTraverseN.workersFinished`); duplicate of open upstream PR #4736 |
| N4 | `io.guaranteeCase(f) <-> IO.unit.bracketCase(_ => io)((_, e) => f(e))`, "This equivalence always holds" (`IO.scala:516-518`; `:490` for `guarantee`/`bracket`) | medium / medium | **open** (`core.IO.guaranteeCase.unitBracketCase`); no counterexample in the model or the real library |
| N2 | `parTraverseN_(f) ≡ parTraverseN(f).void` outcome twin (`K/GC:263-337`) | high / low (`parTraverseN_` not mirrored; needs a mirror and a 50k difftest) | deferred |
| N3 | `IO#guaranteeCase` vs kernel `guaranteeCase` (finalizer error in the error case; commits `40a7dde791`, `4764d05e48`) | low / high | deliberate (reported only by IO); not stated |
| N5 | `parTraverseN`: "no task starts after an error" (`K/GC:137-138`) | low | deliberate: `IOSuite.scala:1671-1715` accepts a worker that starts and is canceled; not stated |
| N6 | `Resource.both` passes the `ExitCase` to both sides (`Resource.scala:248-258`) | medium / low (cost) | 6 real-library probes match the doc (`spikes/resource-both`); not registered |
| N7 | `Queue.unbounded` capacity `Int.MaxValue` | — | track Q area |

N1 details: [parTraverseN model](../cats-effect/partraverse-model.md#ce-0142-workers-not-finished-phase-8-batch-86-track-n). `lake exe ptfinsmoke` (new): draws `n` 1..3, 1..6 inputs, behaviour per input (cedes 0..2, then `pure`, two errors, `canceled`, `never`), three `HashSet` orders, 600 schedule choices (preempt 1 in 4 from bits 16-17), fuel 20,000; prints the coverage. `ptfinsmoke 20000 0`: 1377 patterns, 17,210 completed runs, v3.7.1 668 violations, fixed twin 0; `ptfinsmoke 20000 5000000`: 1308 patterns, 17,240 completed, 677 and 0. The outcome claims of statements 5–7 hold on both models in all runs. Exit 2 if v3.7.1 shows no violation (the tool sees the bug), exit 1 if the fixed twin breaks.

N4 details: [guarantee and bracket model](../cats-effect/bracket-model.md). Real library (`spikes/guaranteecase-bracket/Smoke.scala`, TestControl, random single-fiber programs, an `f` that reads the outcome and throws on `Canceled` with probability 1/5, outside cancel at none/0/1/2/3 s): 300 seeds base 0 and 4000 seeds base 100000: 1500 and 20,000 equal pairs, 0 different; the wrong `rel` `(_, _) => f(Canceled)` differs in 86 of 150 and 1152 of 2000. Model (`twinsmoke ... guaranteeCaseIsUnitBracketCase`, exact sets, bound 3000): 300 samples (depth 3, base 0): 284 equal, 0 different, 16 inconclusive, 0 hypothesis failures; wrong `rel` `_ => f(Canceled)` (every 10th sample): 17 different of 30..

## Batch 8.7, track N2: new candidates, second round (2026-12-15)

Raw: [track N2 notes](../../raw/project-decisions/2026-12-15-phase8-track-n2-notes.md). Same method as track N, in modelled areas that track N did not cover.

| # | Candidate (source) | Value / feasibility | Outcome |
|---|---|---|---|
| T1 | `timeout`/`timeoutTo` of an uncancelable source never times out (`IO.scala:807`, `:840`; `GenTemporal.scala:86`, `:121`) | high / high | **CE-0143** refuted for `d = 0`; `d > 0` open |
| T2 | `timeoutTo` fallback runs masked | medium / high | known upstream (#4731, open); not stated |
| D1 | `Deferred` complete-once, no lost wake-up; twin `AsyncDeferred` | medium / medium | not started |
| G1 | `io.guarantee(f) <-> IO.unit.bracket(_ => io)(_ => f)` (`IO.scala:487-491`) | low / high | not started (same shape as N4) |
| R1, S1, A1 | `Ref#access` ABA, `GenSpawn#never` example, `AtomicCell#evalModify` atomicity | low | documented or hedged or not promised |

T1 details: [Queue and timeout model](../cats-effect/queue-model.md#ce-0143-timeout-of-an-uncancelable-source-phase-8-batch-87-track-n2). `lake exe tosmoke` (new): random closed bodies (depth <= 3), `d` in 0..3, 40 `pick` choices from bits 16 and up; checks the token on every finished run, runs the wrong `timeoutTo` on `d > 0`; exit 1 on a `d > 0` violation, 2 if the wrong function or CE-0143 is not seen, 3 on a weak draw. `tosmoke 200000 0` and `100000 7000000`: `d > 0` 0 violations in 225,123 runs; `d = 0` 2,699 fallbacks; the wrong function breaks 53,695.

Review batch 27 ([review](../../review/2026-12-15-review-batch-27.md)): `core.IO.timeoutTo.uncancelableNoFallback` FAITHFUL (refuted, CE-0143; no upstream duplicate; citation slips `:843` → `:840`, `GenTemporal.scala:86`, `:121`). `core.IO.timeoutTo.uncancelableNoFallback.pos` HOLLOW: a `timeoutTo` that always errors or never runs the source keeps the token `0`; strengthen with "will return the source's outcome" (`IO.scala:833-835`) before any proof (C2). Batch 8.7 gate PASS on C1–C3.

## Batch 8.8, track N3: review 27 C2, new candidates, third round (2026-12-15)

Raw: [track N3 notes](../../raw/project-decisions/2026-12-15-phase8-track-n3-notes.md).

| # | Candidate or task (source) | Outcome |
|---|---|---|
| C2 | restate `core.IO.timeoutTo.uncancelableNoFallback.pos` with "will return the source's outcome" (`IO.scala:833-835`) | done: token `0` and `SourceOutcome` (summary of the source alone, handle names erased); kernel wrong functions always error, never run the source, never return; still **open** |
| N1, N2 | citation slips (`IO.scala:840`, `GenTemporal.scala:86`, `:121`, `IO.scala:833-834`) in Lean, registry, CE-0143, reproducer, `Probe.scala`; review-27 duplicate queries | done (raw notes are not edited; the N2 raw note keeps the old numbers) |
| D1 | `Deferred`: complete true exactly once, every waiting `get` woken with the value (`Deferred.scala:33-41`, `:246-249`); `AsyncDeferred` twin | **open** (`core.IODeferred.completeOnceWakesAll`); no counterexample in the model or the real library (both implementations) |
| G1 | `io.guarantee(f) <-> IO.unit.bracket(_ => io)(_ => f)` (`IO.scala:490`) | **open** (`core.IO.guarantee.unitBracket`); no counterexample in the model or the real library |

Details: [Queue and timeout model](../cats-effect/queue-model.md) (C2), [Deferred model](../cats-effect/deferred-model.md) (D1), [guarantee and bracket model](../cats-effect/bracket-model.md) (G1). Smoke and real-library counts: the raw note.

Review batch 28 ([review](../../review/2026-12-15-review-batch-28.md)): `.pos` (restated) HOLLOW, narrow: a `timeoutTo` that always throws a fatal error meets it (`fatal`/`uncaught`/`aborted` summaries are not compared); fix before any proof (C2). `core.IODeferred.completeOnceWakesAll` FAITHFUL (open; citation `Deferred.scala:33-41`). `core.IO.guarantee.unitBracket` FAITHFUL (open; `WellFormed f` is a type invariant). Review 27 C2 closed in its letter, N1/N2 fixed. Batch 8.8 gate PASS on C1–C3.

## Batch 8.9, track N4: review 28 C2, new candidates, fourth round (2026-12-15)

Raw: [track N4 notes](../../raw/project-decisions/2026-12-15-phase8-track-n4-notes.md). Areas with low coverage: `Resource` combinators, `IO.race`/`both` cancel paths, `Ref`/`IOLocal`, `Dispatcher`/`Supervisor`.

| # | Candidate or task (source) | Outcome |
|---|---|---|
| C2 | `.pos`: an always-fatal `timeoutTo` met it (review 28) | third conjunct `PlainInput env body → isFatalOrUncaught o.summary = false`; kernel `fatalCall_breaks`, `uncaughtCall_breaks`; tosmoke 0 fatal in 225,123 plain runs; still **open** |
| D1 | citation `Deferred.scala:33-41` (Lean, registry, wiki) | done |
| L1 | `IOLocal#update`/`modify`: an exception of the function (twin `Ref#update`; run-loop invariant) | **CE-0144** refuted: `Local` has no `try` (`IOFiber.scala:1061`), the fiber is dropped, `attempt`/`guarantee`/`timeout` hang; reproduced on v3.7.1 and series/3.x |
| R1 | `Resource.race` cancels the winner when the loser self-cancels | same as `GenSpawn#race` (deliberate since 3.5); not stated |
| R2 | `Resource.start` fiber state protocol, `memoizedAcquire` | read; no defect found; not stated |

L1 details: [IOLocal model and CE-0144](../cats-effect/iolocal-model.md). C2 details: [Queue and timeout model](../cats-effect/queue-model.md).

## Batch 8.10, track N5: audit of user-code calls, new candidates, fifth round (2026-12-15)

Raw: [track N5 audit](../../raw/project-decisions/2026-12-15-phase8-track-n5-audit.md) (every site, guarded or not); [track N5 notes](../../raw/project-decisions/2026-12-15-phase8-track-n5-notes.md).

| # | Candidate or task (source) | Outcome |
|---|---|---|
| A1 | CE-0144 follow-up: every `IOFiber.runLoop` case, `SyncIO.runLoop`, continuations, `done`, `scheduleOnForeignEC` | only `Local` (`IOFiber.scala:1061`, CE-0144) calls user code with no `try`; `evalOn` with an `ExecutionContext` whose `execute` throws (not `RejectedExecutionException`) drops the fiber: exotic input, not filed |
| A2 | std/kernel user calls: `SyncRef`, `LensRef`, `MapRef`, `IOLocal`, `Supervisor` restart, `Dispatcher` | guarded, or not reachable (`Supervisor.apply(await, checkRestart)` is `private[std]`) |
| A3 | `Resource#allocatedCase`: `continue(head(b), ...)` is a strict argument before `.onCancel`/`.onError` (`Resource.scala:507-510`) | **CE-0145** refuted: a throwing `flatMap`/`map` function after `make` leaks the release on `allocated`, `Resource#attempt`, `Hotswap#swap`; `use` releases; reproduced on v3.7.1 and series/3.x, not on series/3.7.x (PR #4630) |
| A4 | `IO#guaranteeCase`, `IO.bracketFull`: `finalizer(Outcome.canceled)` is built at once (`IO.scala:525`, `:1829`) | not filed: a release that throws for `Canceled` fails every call (deterministic); IO and kernel agree |

A3 details: [Resource use model, CE-0145](../cats-effect/resource-use-both-model.md). Format: [rThrow](difftest-program-format.md).

Review batch 30 ([review](../../review/2026-12-15-review-batch-30.md)): `kernel.Resource.allocated.releaseOnError` **FAITHFUL** (refuted, CE-0145; fixed twin, three kernel wrong functions). The unfiled candidates X1–X3 have valid reasons; X3 should also list `Resource.scala:509` (`rel(ExitCase.Canceled)` of a `makeCase` release) and the eager `FunctionK` of `Resource#mapK` (N2). `res_make_done` does not hide mismatches. Batch 8.10 gate PASS on C1 (CI on `67b463b`, difftest self-test within 60 s: the run on `7fce046` failed at 60.2 s) and C2 (paranoid runs on a commit with `67b463b`).

## Batch 8.11, track N6: CE-0145 follow-ups, new candidates, sixth round (2026-12-15)

Raw: [track N6 notes](../../raw/project-decisions/2026-12-15-phase8-track-n6-notes.md) (probe table over v3.7.1, series/3.x, series/3.7.x).

| # | Candidate or task (source) | Outcome |
|---|---|---|
| F1 | CE-0145 follow-ups: other `allocatedCase` users (`allocated`, `attempt`, `evalOn`, `start`, `race`, `memoize`, `onCancel`, `uncancelable`, `Hotswap#swap`, `mapK` `Bind` case, kernel-default `guaranteeCase`) | same root cause (`Resource.scala:507`): leak on v3.7.1 and series/3.x, release on series/3.7.x (PR #4630); no new record |
| F2 | `both`, `par`, `combineK`, `mapK` under `use`, `guarantee` with a constant finalizer | release (fold-based or no early call); `combineK` falls back and returns the finalizer (not a leak) |
| F3 | `Resource#guaranteeCase` `:599`: `fin(Succeeded(...)).use_` is the receiver of `.handleErrorWith` | **CE-0146** refuted (`kernel.Resource.guaranteeCase.releaseOnFinError`): a `fin` that throws for `Succeeded` leaks the release, also under `use`; reproduced on v3.7.1, series/3.x and series/3.7.x |
| F4 | `allocatedCase` `:509` `rel(Canceled)`, `mapK` `FunctionK` on `Eval`/`Allocate` | X3/X2 of track N5 (eager, deterministic or exotic); not filed. Correction (review batch 31): the track said the eager call is at `:508`; at v3.7.1 `:508` is `poll(continue(...))` and `:509` is `.onCancel(rel(ExitCase.Canceled))`, so review 30 was right (series/3.7.x is one line off) |
| R3 | `GenSpawn#race` rule 3 ("returns the result of the loser"); `IO.race` uses the default | the loser is canceled first (`GenSpawn.scala:409`, `:420`); deliberate since `f368f52b92` (laws changed with it); Scaladoc stale; not stated |
| B3, F1', M1 | `both` rule 3, `Ref#flatModify` mask, `MapRef.defaultedMapRef` access law | match the docs (real-library probe `spikes/n6-probe/Probe2.scala`) |

F3 details: [Resource use model, CE-0146](../cats-effect/resource-use-both-model.md#ce-0146). Format: [rGuaranteeCase](difftest-program-format.md).

Review batch 31 ([review](../../review/2026-12-16-review-batch-31.md)): `kernel.Resource.guaranteeCase.releaseOnFinError` **FAITHFUL** (refuted, CE-0146; fixed twin, three kernel wrong functions). `cloCallX` differs from Phase 5 `cloCall` only on `rel2` (`applyRel` gives `notMirroredCode`). The restriction `fin(Canceled) = Resource.unit` is a witness-class restriction (acceptable for a refutation). The follow-up classification by version pattern and the R3 decision (deliberate since `f368f52b92`, stale Scaladoc, issue #3456) are sound. The track's line correction for `Resource.scala:509` is wrong (F4 corrected); `bugs/CE-0145.yaml:88` has the same error (N1). Batch 8.11 gate PASS on C1 (CI on `8d93d3d`) and C2 (paranoid runs with the Q6 heavy modules).

## Batch 8.12, track N7: IO finalizers, user callbacks, Dispatcher, seventh round (2026-12-16)

Raw: [track N7 notes](../../raw/project-decisions/2026-12-16-phase8-track-n7-notes.md) (probe table on v3.7.1, duplicate searches).

| # | Candidate (source) | Outcome |
|---|---|---|
| D | `Dispatcher#unsafeToFutureCancelable`: the result Future after a cancel (twin `IO#unsafeToFutureCancelable`, `IO.scala:1092-1102`) | **CE-0147** refuted (`std.Dispatcher.canceledFutureFails`, heavy): the Future stays pending; `promisory` (`Dispatcher.scala:300-321`) completes it only in `redeemWith`. Fixed twin 33, wrong functions 5 and 7. Reproduced on v3.7.1, series/3.x and series/3.7.x |
| F | `IO#guaranteeCase`, `bracketCase`, `onError`: a finalizer that throws for `Errored` replaces the error, not reported; one that raises is reported | not filed: no leak, the documented `guaranteeCase`/`bracketCase` equivalence holds, the kernel default agrees (like a Java `finally`; track N5 A4 class) |
| A | `async`, `async_`, `cont`, `fromFuture`, `fromFutureCancelable` edge cases (A1-A12) | as documented |
| T | `timeout`, `timeoutTo`, `timeoutAndForget` of a masked self-cancel: hang | duplicate of issue #3396 (closed, "biased race"); idiom of `race` rule 8 |
| R | `raceOutcome(canceled, canceled)`, `uncancelable(canceled)` | as documented |

D details: [Dispatcher model, CE-0147](../cats-effect/dispatcher-model.md).

Review batch 32 ([review](../../review/2026-12-16-review-batch-32.md)): `std.Dispatcher.canceledFutureFails` **FAITHFUL** (refuted, CE-0147; fixed twin 33, wrong functions 5 and 7). Variant 0 is unchanged. #2448 (by a user, no labels) names only self-cancel, so the correction of track P7D is right; the record should not call it a maintainers' list (N1). Row F: not filing is defensible, but the precedent is track N row N3 (`40a7dde791`, `4764d05e48`: `reportError` keeps the primary error), not N5 A4; a finalizer function that throws bypasses `reportError` while one that raises does not, a throw-vs-raise asymmetry still to record or explain (N4). Row T: duplicate of #3396, confirmed.

## Batch 8.13, track N8: review 32 N2-N4, Dequeue/PQueue, eighth round (2026-12-16)

Raw: [track N8 notes](../../raw/project-decisions/2026-12-16-phase8-track-n8-notes.md) (probe tables V, G, Q, Q2, Z; duplicate searches; Lean runs).

| # | Candidate or task (source) | Outcome |
|---|---|---|
| N3 | Success companion of CE-0147: with no cancel, the result Future holds the result or the error | new open row `std.Dispatcher.futureHoldsResult` (value harness, namespace 163); kernel witnesses for both kinds; wrong functions 34 (always fails) and 35 (always `()`) break it; real library 2000/2000 per kind |
| N2 | CE-0147: cancel before the task starts (Unstarted path) | reproducer scenario (D) (`sequential`, second effect canceled while the first runs): result Future PENDING, effect never runs; v3.7.1, series/3.x, series/3.7.x |
| N4 | `IO#guaranteeCase`/`bracketCase`: finalizer function throws vs raises for `Errored` (`IO.scala:527`) | **candidate, not filed**: a throw loses the primary error and is not reported, a raise keeps it (`reportError`, commits `40a7dde791`, `4764d05e48`); low; a Lean refutation needs a fixed-twin variant in `Model/Bracket.lean` |
| Z1 | `Dequeue.bounded(0)` on the CE test "respect fifo order with zero capacity" (`QueueSuite.scala:155-167`; twin `Queue.bounded(0)`) | **CE-0148** refuted (`std.Dequeue.zeroCapacityFifo`, heavy): waiting offerers change order (`Dequeue.scala:208-212`, `:180`); reproduced on v3.7.1, series/3.x, series/3.7.x |
| Q, Q2, Z2 | capacity 0: `tryTake` gives `None` while an offerer waits; `size` above capacity | not filed: same root as Z1 or not promised (`Queue.bounded(1)` has the same `size`) |
| Z1b | FIFO of waiting offerers with capacity 1 | not filed: `Queue.bounded(1)` reorders too, no CE test; raises `maybe_intended` of CE-0148 |

Also: track N7's "F2k (kernel default)" was IO's own instance (`IO.scala:2026-2027`); probe G3/G4 run the real kernel default. Details: [Dispatcher model](../cats-effect/dispatcher-model.md), [Dequeue and PQueue model](../cats-effect/dequeue-pqueue-model.md#ce-0148), [Bracket model](../cats-effect/bracket-model.md).

Review batch 33 ([review](../../review/2026-12-16-review-batch-33.md)): `std.Dequeue.zeroCapacityFifo` **FAITHFUL** (refuted, CE-0148): `ZeroFifoT` is a fair reading of `QueueSuite.scala:155-167`, the track D mirror is unchanged, the path `Dequeue.scala:208-212`, `:163`, `:180` is right, and `Queue.scala:441` is the missing check. `std.Dispatcher.futureHoldsResult` **FAITHFUL** (statement, open; variant 0 unchanged; v34, v35 kernel). CE-0147 (D) fits `Dispatcher.scala:343-349`, `:453-454`. N4 candidate: "not filed" is justified (no model variant for a throwing finalizer yet); review 32 N4 closed. Notes: CE-0148 refutes with k = 4 but the reproducer runs k = 5 only, and `ordinary_inputs` is one run (N3); a value statement is met by a Dispatcher that never runs a task (N4).

## Batch 8.14, track N9: review 33 N3, Semaphore/Mutex, latch/barrier, Hotswap, ninth round (2026-12-16)

Raw: [track N9 notes](../../raw/project-decisions/2026-12-16-phase8-track-n9-notes.md) (probe table, k table of CE-0148, model schedule search, duplicate searches). Areas with no earlier round: Semaphore/Mutex, CountDownLatch/CyclicBarrier, Hotswap (only a CE-0145 follow-up before).

| # | Candidate or task (source) | Outcome |
|---|---|---|
| N3 | CE-0148 reproducer with k = 4 (the Lean run), more runs and both runtimes | done: k = 4 and k = 5 in the REPRODUCED condition (20 TestControl and 20 default-runtime runs each); **k = 3 also breaks** on the real library (v3.7.1 11/20, 6/20), k = 2 never; `ordinary_inputs` corrected; fixed twin variant 71 (`Queue.scala:441` check) keeps the order on k = 4 and 5 (kernel) |
| H1, H2 | `Hotswap#swap` returns the newly allocated `R` (`Hotswap.scala:57-58`; twin: the same method in v3.6.4) | **CE-0149** refuted (`std.Hotswap.swapReturnsOwn`, heavy): since 3.7.0 `swap` is two lock sections (`:109-113`); a concurrent `swap` makes it return the other fiber's resource, a concurrent `clear` makes it raise `NoSuchElementException`; v3.7.1 181/200 and 93/200 rounds, series/3.x and series/3.7.x reproduce, v3.6.4 0/200 |
| M1–M4 | `MutexSuite` tests (FIFO on non-race cancel, canceled waiters, concurrent cancels during release, canceled acquire) on the documented twin `Semaphore(1).permit` | agree (both pass); not stated |
| B | `CyclicBarrier` race 1 (canceled after release, counted for the trip); `AtomicCell` `async`/`concurrent` twins | read only: known model fact / same code shape; not filed |
| F | finalizer throw vs raise (track N8 N4) | not settled: a fixed twin needs a change of `Model/Bracket.lean`, which most heavy modules import (not cheap) |

Details: [Hotswap model](../cats-effect/hotswap-model.md#ce-0149), [Dequeue and PQueue model](../cats-effect/dequeue-pqueue-model.md#ce-0148), [Semaphore and Mutex model](../cats-effect/semaphore-mutex-model.md).

Review batch 34 ([review](../../review/2026-12-16-review-batch-34.md)): `std.Hotswap.swapReturnsOwn` **FAITHFUL** (refuted, CE-0149): the model `hswapIO` has the two lock sections of `Hotswap.scala:109-113`; the hypotheses are test shapes; the `preempt` schedule is an allowed `PChoice` list. CE-0148 variant 71 adds only the check of `Queue.scala:441`. Rows M1–M4, B, F: outcomes justified (F carried a second time, N5). Note N2: the CE-0149 `possible_fix` sketch nests `nes.swap` (its own `uncancelable`) in an outer `uncancelable`, so the lock wait can no longer be canceled.

## Batch 8.15, track N10: review 34 N3 and N5, tenth round (2026-12-16)

Raw: [track N10 notes](../../raw/project-decisions/2026-12-16-phase8-track-n10-notes.md) (fixed-twin runs, schedule search, N5 decision, probe table, duplicate searches). Areas with the fewest earlier rounds: Queue families, `SyncIO`, the IO finalizer region, `MapRef`.

| # | Candidate or task (source) | Outcome |
|---|---|---|
| N3 | fixed twin of `Hotswap#swap` (one lock section, v3.6.4 `Hotswap.scala:131-139`) | variant 51 (`Std/HotswapFixedSwap.lean`, wrapper environment; variant 0 unchanged); kernel runs `fix_ref`, `fix_clr` (same inputs and schedule as the refutation) meet the `hsSwapOwn` conclusion (`Proofs/Phase8/HotswapSwapOwnFixed.lean`, heavy); schedule search k = 0..129: variant 0 breaks for k = 109..129 on both inputs, variant 51 never |
| N5 | finalizer throw vs raise (track N8 N4, carried twice) | settled, option (a): **CE-0160** refuted (`core.IO.guaranteeCase.finalizerErrorKeepsPrimary`); `Model/Bracket.lean` unchanged (variant 0 mirrors the eager call), so no heavy rebuild |
| R1 | `tryTakeN(Some(0))` on all queue kinds (twins) | all 7 kinds throw eagerly; agree, not stated |
| R2 | `finalizer(Outcome.canceled)` called on every run (`IO.scala:525`, kernel, `Resource.makeCase`) | probe confirms (also the function is called for `Canceled` then `Succeeded`); same class as track N5 A4, not filed |
| R3 | `SyncIO` throw vs raise (kernel default `guaranteeCase`) | same asymmetry (E2 vs E1, no report); added to CE-0160 |
| R4 | `MonadCancel.Uncancelable#uncancelable` = `body(IdPoll)` (`SyncIO`), twin `IO.uncancelable` | `SyncIO` runs the body once at build time, a throw escapes `attempt`; not filed (design since `8925a34577`; laws assume a pure body) |
| R5 | `MapRef` `access` twins | covered by track M (CE-0130); not repeated |

Details: [bracket model](../cats-effect/bracket-model.md#ce-0160), [Hotswap model](../cats-effect/hotswap-model.md#ce-0149).

Review batch 35 ([review](../../review/2026-12-16-review-batch-35.md)): `core.IO.guaranteeCase.finalizerErrorKeepsPrimary` **FAITHFUL** (refuted, CE-0160): `Model/Bracket.lean` (unchanged) calls the finalizer inside the `gcOnError` closure and passes a throw through, as `IO.scala:527` with `onError` (`:605-606`). `CanceledProg` is undocumented but only removes the N5 A4 class (weaker statement, stronger refutation). CE-0149 variant 51 mirrors `v3.6.4` `Hotswap.scala:131-139`; review 34 N3 and N5 closed. Rows R1, R2, R4, R5: "not filed"/"not stated" justified. Notes: cite `IO.scala:305-326` both ways (N1); `core.IO.bracketCase` in `rows` not run by the statement (N2).

## Batch 8.16, track N11: review 35 N2, eleventh round (2026-12-16)

Raw: [Track N11 notes](../../raw/project-decisions/2026-12-16-phase8-track-n11-notes.md) (N2 change, outcome sets, probe table, duplicate searches). Areas with the fewest earlier rounds: Supervisor, the unbounded Dequeue/PQueue under cancel, `IOLocal`, `AtomicCell`, `parTraverseN_`. Kind (a): tests that run on some twins only, and throw-vs-raise twins of CE-0160.

| # | Candidate or task (source) | Outcome |
|---|---|---|
| N2 | `core.IO.guaranteeCase.finalizerErrorKeepsPrimary` lists `core.IO.bracketCase` but ran only `guaranteeCaseIO` | statement is now `guaranteeCaseKeepsPrimary ∧ bracketCaseKeepsPrimary` (the `IO#bracket` Scaladoc example, `IO.scala:308-324`); each part refuted on its own (`bc_throw_outcomes`: `{Errored(E2), no report}`); witness `bc_raise_sat`; fixed twin both forms `{Errored(E1), [E2]}`; `Model/Bracket.lean` unchanged |
| S1 | `cancelableTakeTests` (`QueueSuite.scala:793-892`) on `Dequeue.unbounded`, `PQueue.unbounded` (not run upstream) and the bounded ones | 200 rounds each: no lost element or taker; agree, not stated |
| S2 | "synchronous queue - not lose offer when taker is canceled" (`QueueSuite.scala:85-113`) on `Dequeue.bounded(0)`, `PQueue.bounded(0)` | 300 rounds each: agree, not stated |
| T1 | `Resource.make`/`makeCase`/`onFinalizeCase` release throws vs raises when `use` fails | same cause as CE-0160 (`Resource.fold` uses `F.bracketFull`); added to CE-0160 (reproducer cases E, F) |
| T3 | `IO#onError(pf)`: `pf` throws vs raises | both `Left(E2)`; agree with `ApplicativeError.onError` (PR #4121) |
| P1 | `parTraverseN` / `parTraverseN_` / `parTraverse` / `parTraverse_` with a self-canceling task, masked | unmasked: all `Canceled`; masked: only `parTraverseN_` returns, the others hang (`canceled *> never`); masked self-cancel class of track N7 row T (#3396); not filed |
| L1 | `IOLocal#asLocal.local(fa)(f)` (new in 3.7.0) with a throwing `f` | hangs: same cause as CE-0144 (`local` calls `modify`); added to CE-0144 |
| A1 | `AtomicCell#modify`/`evalModify`/`evalUpdate`: throw vs raise | agree (value unchanged, lock free) |
| S3 | `Supervisor#supervise` racing the release, `await` false and true | 490 rounds each: accepted or rejected, no body after the release; agree |

No new bug record (CE-0161..CE-0164 and namespaces 167–174 unused). Details: [bracket model](../cats-effect/bracket-model.md#ce-0160), [IOLocal model](../cats-effect/iolocal-model.md#ce-0144-refuted).

Review batch 36 ([review](../../review/2026-12-16-review-batch-36.md)): `core.IO.guaranteeCase.finalizerErrorKeepsPrimary` **FAITHFUL** (refuted) as a conjunction; `¬A → ¬(A ∧ B)` is valid and each part has its own refutation. Correction of row T1 (N1): `Resource.make` calls `release(a)` when the acquire finishes (`Resource.scala:900-902`, `:826-831`), so a throwing `make` release fails the acquire and reproducer case E shows that eager call, not `IO.scala:527`; an always-throwing `onFinalizeCase` function throws on the eager `Outcome.canceled` call (`IO.scala:525`). Only `makeCase`/`onFinalizeCase` with an `Errored`-only throw (probe T4a) is the CE-0160 path. Row L1: `asLocal` exists since 3.6.0, only `asLocal[F]` is new in 3.7.0 (N6). Row P1 "not filed" confirmed; record it as a known twin difference under a mask (N7). Other rows accepted.

## Batch 8.17, track N12: review 36 N1, N4, N6, twelfth round (2026-12-16)

Raw: [Track N12 notes](../../raw/project-decisions/2026-12-16-phase8-track-n12-notes.md) (N1 probe table, N4 coverage, N6 tags, round table, duplicate searches). Areas with the fewest earlier rounds: memoize (0), Semaphore/Mutex (1), latch/barrier (1), `SyncIO` (1), the concurrency combinators of `Resource` (read only in track N4). Method: version twins (diff v3.6.3 to v3.7.1), tests that upstream runs for some combinators only.

| # | Candidate or task (source) | Outcome |
|---|---|---|
| N1 | CE-0160 `Resource` claims (review 36 N1) | probe T4a (`makeCase`, release throws for `Errored` only): `Left(E2)`, nothing reported, `use` ran; `make` (T1a) and an always-throwing `onFinalizeCase` (T2a) throw before `use`. Reproducer cases E, F now use `makeCase`; `REPRODUCED CE-0160` on v3.7.1 and series/3.x |
| N4 | axiom check of `bracketCaseKeepsPrimary_refuted` (review 36 N4) | the registered `finalizerErrorKeepsPrimary_refuted` now uses both refutations in its term, so `lake exe audit` (`collectAxioms`) checks both; type unchanged |
| N6 | CE-0144 `asLocal` text (review 36 N6) | `asLocal` since v3.6.0 (`IOLocal.scala:243`), `asLocal[F]` new in v3.7.0; record and wiki fixed |
| R | issue #4489 leak tests (`ResourceSpec`) run only for `timeout`, `racePair`; same check on 14 other `Resource` combinators | 300 runs each, 0 leaks; agree, not stated |
| E | `Spawn[Resource]` `raceOutcome`/`racePair`/`bothOutcome` report the error they return as an unhandled fiber error (`IOFiber.scala:1099-1104`); `IO` twins do not | 200 runs: 200, 198, 46 reports; `IO` 0; also 3.5.7, 3.6.3, series/3.x. Duplicate of open issue #4697 (fix PR #4712); not filed |
| S, V, Mu | `Semaphore#count` with canceled waiters; invalid arguments (throw vs raise) in std; Mutex vs `Semaphore(1)` on 3.6.3 | CE-0060 already; all throw at call time (agree); same results as v3.7.1 (agree) |
| M1 | `memoize`: the last `get` canceled after `fa` ends but before the result is stored, so `fa` runs again | read only; the window has no async boundary (TestControl cannot reach it); not stated, candidate for a model run with a cancel |

No new bug record (CE-0161..CE-0164 and namespaces 167–174 unused), no new Lean or heavy module. Details: [bracket model](../cats-effect/bracket-model.md#ce-0160), [Resource model](../cats-effect/resource-model.md#gotchas), [registry and audit](registry-and-audit.md#gotchas).

## Gotchas

- A kernel `decide` over an exact outcome set grows fast with `cede`s: the first CE-0141 witness (`cede >> raise`, a 3-`cede` continuation) went over 25 GB. A failing effect with no `cede` gave 430 states.
- `rw [h] at thm` fails when `thm` is a global theorem ("expected single reference to variable"): copy it first (`have hr := thm`).
- A `variable` cannot follow a doc comment (`/-- -/`); use a plain comment.
- `match` on many `Nat` literals with a recursive call can hit `maxRecDepth` in a compiled tool; an `if` chain avoids it.
- `pkill -f <pattern>` can match the calling shell; kill only known PIDs.
- A recursive `def` in a `TwinChecks` or `HeavyProofs` module fails `tools/ModuleAxioms.lean` (a `partial` `_unsafe_rec`); write it as a `List.foldl` over `List.range fuel` (track G, `runSchedStatePFixed`).
- Take random values from the high bits of an LCG mod `2^k` (`x / 65536`): bit `i` has period `2^(i+1)`, so `x % 4` repeats every 4 draws and two low-bit draws in a row are coupled. Print a coverage check (patterns, inputs per class) in the tool itself (track R).
- A linear seed map (`seed * 7919 + 13`) makes bit 16 of the first draw nearly constant over a short window of consecutive seeds (40 seeds: 8 of 16 patterns of 4 bits). Use the multiplier 2654435761, and print the coverage over the seeds of the run itself (track S).
- `hssmoke` is slow: 400 runs `v0` take about 30 min; the variant battery takes about 30 min for 20 runs.
- `WellFormed lib [] env (bracketCaseIO …)` is never true: `IO#bracketCase` names the library closure `_ => this` (odd id), and a library closure is available only if held (decision 58). A statement must not have it as a hypothesis (it is vacuous); state `WellFormed` of the user parts instead (track N, found by the satisfiability witness).
- `twinsmoke` prints a family only at its end; the 4th argument runs one family (track N).
- A one-sentence safety claim ("X never happens") alone fails the wrong-function test: "always error" meets it. Pair it with the result half of the same Scaladoc or name a companion (review batch 27).
Review batch 29 ([review](../../review/2026-12-15-review-batch-29.md)): `.pos` **FAITHFUL** (open; review 28 C2 closed: kernel `fatalCall_breaks`, `uncaughtCall_breaks`; `PlainInput` guards only the third conjunct). CE-0144 rows `core.IOLocal.update.errorValue`, `core.IOLocal.modify.errorValue` **FAITHFUL** (refuted). Batch 8.9 gate PASS on C1 (CI on `8cebcfa`) and C2 (paranoid runs on a commit with `8cebcfa`).

- A library closure that user code calls with an argument of the wrong type gives the model's ill-typed marker, a fatal error (`code 999999`). A "no fatal" claim must exclude library closures in user programs (`PlainInput`, track N4).
- The run loop has one user-code call with no `try`: `Local` (`IOFiber.scala:1061`). Look for such gaps by comparing the `try` pattern over all cases of a run loop (track N4, CE-0144).
- A model statement with a `Sleep` race cannot show real-time effects: the replay scheduler moves time only when nothing is ready, so a positive timer never fires before a ready fiber runs (track N2).
- An exact-set tool (`twinsmoke`) is slow: about 7 min per 100 law samples at depth 3 (bound 3000).
- Comparing two programs' results needs the names of runtime objects erased: a fiber handle in a result has another id when the other program allocates more fibers (track N3, `resultKey`).
- A sampled existential check ("some run of the other program has this result") gives false misses for rare schedules: escalate (many more schedules) before reporting a miss (track N3: 4 false misses in 83,000 seeds without escalation).
- A comparison that skips some summary kinds (`fatal`, `uncaught`, `aborted`) for an observation-cut reason leaves a wrong function that always ends in a skipped kind: check the wrong-function test once per skipped kind (review batch 28).
- A free fuel variable in a run lemma (`f + 7`) needs one more fuel step than the halt (`runSchedState` matches on the fuel before it checks `halt`), and the elaborator's `rfl` on a long run needs a higher `maxHeartbeats` (track N3, `src7_nil`).

- For a refuted row, a narrower antecedent (a simpler witness class, for example a pure acquire) is acceptable and makes the refutation stronger; for a proven row it would weaken the claim (review batch 30).
- A strict argument in Scala (`continue(head(b), ...).onError(...)`) runs user code before the handler exists, even when the run loop catches the throw. Look for user calls in the arguments of a call that adds a handler (track N5, CE-0145).
- A mirror whose `Allocate` function returns the release of an inner `allocatedCase` passes on `rel2` (`RelFn.guarantee`); the Phase 5 `applyRel` of an outer `allocatedCase` does not mirror it (fatal 900002). Apply it with `ResourceUse.applyRelX` in the Phase 5 closures `allocK`/`onErrorH` (`ResourceGuarantee.cloCallX`; track N6, found by the 50k difftest, 213 mismatches). Do not wrap the value in an extra `.map`: one more run-loop step changes `steps` under `autoYieldThreshold` (911 mismatches).
- The receiver is strict too: in `fin(x).use_.handleErrorWith(h)` the user call `fin(x)` runs before `h` exists (track N6, CE-0146). Check receivers as well as arguments.
- Check a line citation at the pinned tag (`git show v3.7.1:<path>`), not in a snapshot of another branch: `series/3.7.x` is one line off in `allocatedCase`, and a wrong "correction" of review 30 reached the wiki (review batch 31).
- A generator template that is off by default (weight 0, guarded before its RNG is made) adds difftest coverage without changing the default cases or the self-test time; turn it on with `opcount.py --set` (track N6).
- An uncaught exception that stops the whole model run is a convention, not the real behaviour (the real runtime drops one fiber). A one-fiber refutation transfers; a claim about other fibers after the escape does not (review batch 29).
- A test suite that discards a result (`val (_, cancel) = ...`) is a hint: the discarded value is not tested. `DispatcherSuite` never looks at the result Future after a cancel (track N7, CE-0147).
- To compare two `unsafe*` APIs with the same name, probe both on the same input first; the `IO` twin often documents the expected behaviour (track N7).
- An upstream issue makes a case "known" only for the points it names; read them and check the author before a "known" label covers a class (review batch 32: #2448 names only self-cancel).

- A test that the maintainers added for one twin only (`QueueSuite` "respect fifo order with zero capacity") is a ready-made statement for the other twins: run it on each `extends` sibling (track N8, CE-0148).
- `TestControl.executeEmbed` uses a random seed per run: count results over many runs in a reproducer (track N8).

- A compiled Lean tool that writes to a file buffers `IO.println` until it exits: a long run shows no lines. Flush (`(← IO.getStdout).flush`) after each line, or run short chunks. One compiled `runSchedStateP` run of the Hotswap model (fuel 900) takes about 1 s (track N10).
- A user function in a strict position is called when the program is built or when the handler runs, not when its outcome happens: `finalizer(Outcome.canceled)` runs on every `guaranteeCase` run, and `SyncIO.uncancelable` runs its body at build time (track N10 probes R2, R4).
- A root cause in one combinator reaches every public API built on it: CE-0160 also shows through `Resource#use` (`makeCase` release functions that throw for `Errored` only), CE-0144 through `IOLocal#asLocal.local`. Before a new record, check whether the path goes through a known cause (track N11 T1, L1). Also check *when* the other API calls the user function: `Resource.make` calls `release(a)` at acquire time, so the same output can come from a different cause (review batch 36 N1).
- Read the open issues before a twin difference becomes a record: `Spawn[Resource].raceOutcome` reporting a returned error is open issue #4697, found by the keyword "racePair", not by "unhandled" (track N12 E).
- A test family that a suite applies to some twins only is a cheap source of candidates (`cancelableTakeTests` runs for `Queue.unbounded` but not for `Dequeue.unbounded`, `PQueue.unbounded`); here the other twins pass (track N11 S1, S2).

## See Also

- [Project plan](project-plan.md)
- [Semantics of Cats Effect 3](../cats-effect/semantics.md)
- [Phase 7 batch 7.4 gate report](phase7-batch4-gate-report.md)
- [Review batch 21](../../review/2026-12-14-review-batch-21.md): batch 8.1 gate, 10/10 FAITHFUL, PASS on C1 (CI)
- [Review batch 22](../../review/2026-12-14-review-batch-22.md): batch 8.2 gate, 13/13 FAITHFUL, PASS on C1 (CI); Phase 8 gate PASS on C1–C3 (LCG generator fixes and reruns)
- [Registry and audit](registry-and-audit.md)
- [Phase 8 proofs (track P)](phase8-proofs.md): batch 8.2 ranking of the open entries; `tryHandoff` proven

Audit X3 (orchestrator, after review batch 30): the same eager `finalizer(Canceled)` build also applies at `Resource.scala:509` and in `Resource#mapK` ([batch 8.11 note](../../raw/project-decisions/2026-12-15-phase8-batch11-start.md)).
