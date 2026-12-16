# Phase 8 batch 8.8, track N3: timeoutTo restatement, Deferred, guarantee (2026-12-15)

Source: own work of the track N3 agent on branch `feat/timeout-to-deferred-guarantee-rows` (base `9550d58`), Cats Effect v3.7.1 source at `~/Projects/cats-effect` (read only), scala-cli runs, Lean kernel checks, read-only `gh` searches.

## Candidates and outcomes

| # | Candidate | Source | Outcome |
|---|---|---|---|
| C2 | Review 27: restate `core.IO.timeoutTo.uncancelableNoFallback.pos` with "returns the source's outcome" | Scaladoc `IO.scala:833-835`, `:840` | restated; open; wrong functions refuted in the kernel |
| N1 | Review 27 citation slips | `IO.scala:840`; `GenTemporal.scala:86`, `:121` | fixed in Lean, registry, CE-0143, reproducer, probe |
| D1 | `Deferred`: `complete` true exactly once; every waiting `get` wakes with the value; `AsyncDeferred` twin | `Deferred.scala:29-48`, `:243-254`; `IODeferred.scala:21-80` | stated; open; no violation in model or real library |
| G1 | `io.guarantee(f) <-> IO.unit.bracket(_ => io)(_ => f)` | `IO.scala:490` (Scaladoc `:476-494`) | stated; open; no difference in model or real library |

No new bug record (ids CE-0144.. unused).

## C2: `.pos` restatement

- New conclusion: token `0` and `SourceOutcome env k o`: if the root ends (`done` or `blocked`), some run of the source alone (`rootSrc k` = `IO.ref(0).flatMap(_ => IO.uncancelable(k))`) has the same root summary, after `eraseH` (fiber, ref, deferred, poll and cont ids to 0; odd fn ids to 1). Reason for erasure: the timeout run allocates two more fibers, so handle names differ (first smoke without erasure: 424 false misses of 3000).
- Only the root summary is compared, not `out` or `refs`: escaped fibers can run between the end of the source fiber and the end of the root only with `timeoutTo`, so the observation cut differs.
- Kernel: `pos_satisfiable'` (all hypotheses and the new conclusion on the witness); `errCall_breaks` (body returns error 77), `unitCall_breaks` (returns unit, never runs the source), `neverCall_breaks` (never returns, root blocked) with `src7_summary` (every source-alone outcome for body `pure 7` is `done 7`, proved for free fuel through `outcomes_eq_of_runs` and `runs_of_nil_pick`). `mirror7_run`: the mirror gives `done 7` on that input.
- Gotcha: the free-fuel case split needs one extra step: `| 0..5 => Or.inl rfl | 6 => Or.inr rfl | f + 7 => Or.inr rfl` (runSchedState matches fuel before it checks halt), and `maxHeartbeats 4000000`.
- Not proven: needs a simulation lemma for an arbitrary multi-fiber body under all schedules.
- `lake exe tosmoke 200000 0`: schedCheck 3536 patterns; 27,604 bodies; d = 0 49,942 runs, 1,806 fallback; d > 0 150,058 runs, 0 token violations, 0 outcome misses; wrong (no cancel/join) 35,693 breaks; error / no source / never 150,058 / 69,359 / 133,557 breaks.
- `lake exe tosmoke 100000 7000000`: 15,970 bodies; d = 0 893 of 24,935; d > 0 75,065 runs, 0 violations, 0 misses; wrong 18,002; error / no source / never 75,065 / 34,589 / 66,778.
- Sampling gotcha: with only the same schedule, FIFO and 40 random source schedules, 4 misses showed in the first ~83k seeds (seeds 26857, 70487, 83419, ...). Cause: rare `racePair` orders not sampled. The escalation (3000 schedules, length 80) found a matching source run for each. Final runs: 0 misses.
- Real library `spikes/timeout-uncancelable/SmokeOutcome.scala` (TestControl, random bodies, d > 0): 1500 runs base 0, 0 results not among the source-alone results (same seed + 30 seeds); wrong kinds error / no source / never break 1500 / 1500 / 1332.

## N1 and CE-0143

- Citations: the `timeoutTo` sentence is `IO.scala:840`; `GenTemporal.scala:86` (`timeout`) and `:121` (`timeoutTo`); source-outcome sentence `:833-834`. The track N2 raw note keeps the old numbers (raw is immutable).
- Duplicate queries of review 27 added to `bugs/CE-0143.yaml`.
- `scripts/run_reproducers.sh CE-0143` (v3.7.1): timeout(0) 53 of 200, timeoutTo(0) 53 of 200, control 0 of 200, `REPRODUCED CE-0143`, exit 0. Only comments changed, so the series/3.x result of track N2 still applies.
- Not done (optional review notes): a Lean fixed twin of `timeoutTo` (a latch-based fix is a large model change) and a `d > 0` real-runtime reproducer.

## D1: Deferred

- Statement `Props/Phase8/DeferredOnce.lean` (namespace 153, `core.IODeferred.completeOnceWakesAll`): a script of getters (some canceled later) and completers with values; root allocates `IO.deferred`, starts each action as a fiber, cancels the flagged getters, joins all. Claim: root `done unit`; exactly one `complete` returns true; every getter that reports a value reports the value of the winning completer. Hypothesis: the script has a completer.
- Kernel: `deferredOnce_satisfiable` (script getter, completer 1, canceled getter, completer 2); `getNever_breaks` (get never returns: blocked), `completeTrue_breaks` (complete always true), `getZero_breaks` (get returns 0).
- `lake exe dsmoke 50000 0`: 4758 patterns; 12,323 scripts; 0 violations; wrong break 34,826 / 26,151 / 36,263. `dsmoke 30000 9000000`: 8696 scripts, 0 violations; wrong 20,926 / 15,702 / 21,761. (`dsmoke 2000 0`: 1052 scripts, 0 violations.)
- Real library `spikes/deferred-once/Smoke.scala`: 1000 scripts, `IODeferred` and `Deferred.unsafe` (`AsyncDeferred`), TestControl and default runtime (x20): 0 violations each.
- Limit: no user code in the statement (the actions are harness closures); the `AsyncDeferred` twin is checked only on the real library.
- Gotcha: a flatMap function in a harness must return `UserOut.prog`; `.ret` gives `Abort.illTyped`.

## G1: guarantee as unit bracket

- Statement `Props/Phase8/GuaranteeBracket.lean` (`core.IO.guarantee.unitBracket`): `IOEqv` of `guaranteeIO io f` and `bracketIO IO.unit (_ => io) (_ => f)` for every `LibEnv`, `io`, `f` (`ioOf`, WellFormed), `constProg` use/release.
- Kernel: `guaranteeIsUnitBracket_satisfiable`, `wrongRel_differs`, `wrongGuarantee_differs`.
- `lake exe twinsmoke 300 0 3 guaranteeIsUnitBracket`: equal 284, different 0, inconclusive 16; wrong function different 9 of 30.
- Real library `spikes/guarantee-bracket/Smoke.scala` (300 programs, base 0): same 1500, diff 0; wrong function differs in 120 of 150.
- Open: needs a simulation proof (same as the track N `guaranteeCase` row).
- Reviewer flag: the hypothesis `WellFormed f`.
