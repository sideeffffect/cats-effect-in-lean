# Project plan: Cats Effect v3.7.1 in Lean

> Sources: own plan, written 2026-11-10 from all wiki articles; user asked for "a detailed step by step plan how to do this whole thing"
> Raw: [Phase 7 start](../../raw/project-decisions/2026-11-15-phase7-start.md); [Phase 6 gate passed](../../raw/project-decisions/2026-11-15-phase6-gate-passed.md); [Phase 6 start](../../raw/project-decisions/2026-11-10-phase6-start.md); [Phase 5 gate approval](../../raw/project-decisions/2026-11-10-phase5-gate-approval.md); [User answers Q1–Q3](../../raw/project-decisions/2026-11-10-user-answers-q1-q3.md); [Project plan draft note](../../raw/project-decisions/2026-11-10-project-plan-draft.md); [User decisions on the plan](../../raw/project-decisions/2026-11-10-plan-decisions.md); [Start signal](../../raw/project-decisions/2026-11-10-start-signal.md); [Phase 0 decisions](../../raw/project-decisions/2026-11-10-phase0-decisions.md)

## Overview

The end-to-end plan, from research to bug records. Status: **started 2026-11-10** (user: "Start the process"). Phase 0 runs now; Phases 1–5 follow without a user gate. Work in small steps; push each green step. Open questions for the user: `QUESTIONS.md`.
Each phase has an exit gate. Do not start a phase before the gate of the phase before it passes, except where noted.
Time estimates assume agents do the work and the user reviews at gates. Confidence in the estimates: 0.4.
Confidence in the phase order: 0.75 (same as the [lessons](lessons-for-cats-effect.md) synthesis).

## User decisions (2026-11-10)

1. **Values:** untyped `Val` universe; typed wrappers only in property statements.
2. **Scope:** safety **and** liveness/fairness from the start.
3. **Masks:** model both the `IOFiber` mask counter and the spec (fresh mask ids) in Phase 2.
4. **Execution:** after Phase 0 and "start", agents run Phases 1–5 autonomously in parallel worktrees. The user reviews at the Phase 5 gate.

## Phase 0 results (2026-11-10)

- Step 1 done: all 5 calibration bugs are open and present at v3.7.1 ([Bug history](../cats-effect/bug-history.md)).
- Step 2 done: `TestControl` is seed-random only; a scripted `ExecutionContext` replays and logs chosen schedules ([TestControl](../cats-effect/testcontrol.md)).
- Step 3 done: kernel evaluation is fast enough for witnesses and bounded enumeration ([Kernel evaluation](../lean/kernel-evaluation.md)).
- Step 4 done: `Schedule`, `Fair`, `Terminates` shapes proven on a toy ([Fairness and liveness](../semantics/fairness-and-liveness.md)).
- Step 5 decisions:
  1. Reproducers also run on `series/3.7.x`.
  2. External cancel is a schedule choice in the difftest.
  3. Difftest = replay first, refinement second; step-capped `TestControl` runs are inconclusive.
  4. Use `decide +kernel` for witnesses and `decide_cbv` for enumeration.
  5. Monad transformers stay deferred (Q1 in `QUESTIONS.md`).
- Phase 1 step 2 (inventory) done early: [Inventory](inventory.md).
- Phase 1 steps 1, 3, 4 done: layout, [Registry and audit](registry-and-audit.md), CI jobs.
- Phase 2 steps 1–4 (data) done: [IO ADT and fiber state](../cats-effect/io-adt-and-fiber-state.md).
- Phase 2 step 5 done for one fiber: [Run-loop model](../cats-effect/runloop-model.md). 7 predictions match CE 3.7.1. Next: multi-fiber scheduler and concurrency tags (steps 6–9).
- Phase 3 step 4 started: Lean decoder and `cediff` skeleton in `tools/Difftest/`; sbt job in CI.
- Decisions 11–13 (escaped `poll` = Phase 8 candidate; `RtFn` for runtime closures; `UserEffect.emit` and allocation).
- Phase 2 steps 6 and 8 (part) done: [Scheduler model](../cats-effect/scheduler-model.md); 15 replay cases agree with Scala (hand-translated). Missing: `RacePair`, `Sleep`, foreign `EvalOn`, `IODeferred`, bounded enumerator.
- Phase 3 steps 3 and 5 done: generator, driver, shrinker in `difftest/py/`; 30,000 Scala cases deterministic. Lean does not run cases yet.
- Phase 4 step 1 groundwork done: [Kernel typeclasses model](../cats-effect/kernel-typeclasses-model.md); 33 laws stated, none registered.
- Decisions 14–17 (handle mapping in `cediff`; Lean outcome sets for testcontrol; one registry entry per law and instance; raise weak generator weights).
- Phase 3 step 4 done for replay mode: `cediff` runs the model. 0 mismatches on 203,166 runnable generated cases (25 seeds); `IODeferred` mirrored. CI runs 3 x 2,000 cases. Gaps: `RacePair`, `Sleep`, testcontrol refinement.
- Generator coverage raised: every weak run event now ≥ 5.9% of cases.
- Phase 5 Scala side done: CE-0001 (#4687), CE-0002 (#4627), CE-0003 (#4571) reproduce on v3.7.1 ([Bug history](../cats-effect/bug-history.md)). Lean refutations need `syncStep`, `Resource`, `racePair`, `sleep`, `timeout`, `Queue`.
- Decisions 18–21 (properties may start on the fragment without `sleep`/`racePair`; masked-end `Succeeded` is a Phase 8 candidate; reproducers run at gates).
- Phase 2 steps 8 and 10 done: `RacePair`, `Sleep` mirrored; 150,000 replay cases agree, 0 unsupported. Bounded enumerator with soundness ([Outcome sets and Eqv](../semantics/outcome-equivalence.md)).
- Phase 4 started: 2 IO laws proven, 2 open (see Q3 in `QUESTIONS.md`).
- Phase 5: CE-0001 refuted in Lean ([SyncIO and syncStep model](../cats-effect/syncio-and-syncstep-model.md)); CE-0002, CE-0003 next.
- Decisions 22–25 (laws judged in isolation by default; single-fiber driver allowed when stated; `racePair` loser report twin is a Phase 8 candidate).
- Phase 5: all 3 calibration bugs refuted in Lean and reproduced on v3.7.1 ([Resource model](../cats-effect/resource-model.md), [Queue model](../cats-effect/queue-model.md)).
- Review batch 1: 3 FAITHFUL, 2 HOLLOW (CE-0001 property, `uncancelablePollIsIdentity` statement). Gate not passed yet. Fixes: decisions 26–31.
- Review-1 fixes done: one codec, `WellFormed` hypothesis on all entries, CE-0001 without external cancel (rows 27 → 5), stricter audit (open entries mark no rows; 23 rows `modelled`).
- Difftest v1 (`syncStep`, `Resource`, `Queue`, `timeout`): 58,957 cases agree; idpoll model bug fixed (decisions 32–34). Review batch 2: **gate FAILED** (CE-0001, CE-0002 HOLLOW; CE-0003 FAITHFUL). Fixes: decisions 35–39.
- Review-2 fixes done: `EqvP` (preemption at any iteration); CE-0002 re-proven, fixed twin of PR #4630 passes 9/9; opaque polls in `WellFormed`; CE-0001 non-fatal only, fixed twin of PR #4700 passes 10/10; new candidate CE-0004 (refuted, reproduced on all 3 branches). Decisions 40–43. Review batch 3: all 9 entries FAITHFUL, **gate PASS** ([Phase 5 gate report](phase5-gate-report.md)). User approved the gate on 2026-11-10 ([approval](../../raw/project-decisions/2026-11-10-phase5-gate-approval.md)). Phase 6 is next.
- Phase 6 (derived combinators, `Resource`, `parTraverseN`): review batches 4–10; decisions 47–58 (harness privacy, closure references `Val.fn`, heavy and twin CI matrices, branch protection). 25 of 25 entries FAITHFUL (1 proven, 3 refuted, 21 open); bugs CE-0005, CE-0020, CE-0030 reproduced on v3.7.1 and series/3.x. **Gate PASSED** 2026-11-15 ([Phase 6 gate report](phase6-gate-report.md)). Phase 7 is next.
- Phase 7 started 2026-11-15: batch 7.1 = tracks Q (Queue twins), S (Semaphore, Mutex), L (CountDownLatch, CyclicBarrier); decisions 59–62 ([Phase 7 start](../../raw/project-decisions/2026-11-15-phase7-start.md)). Batch 7.1 **gate PASSED** 2026-11-25: 35/35 entries FAITHFUL (1 refuted CE-0060, 34 open) ([gate report](phase7-batch1-gate-report.md)). Batch 7.2 started 2026-11-25: tracks V (`Supervisor`) and P7D (`Dispatcher`); batch 7.3: `Hotswap`, `AtomicCell`, `Dequeue`, `PQueue`, `MapRef` (decisions 64–65, [batch 7.2 start](../../raw/project-decisions/2026-11-25-phase7-batch2-start.md)). Track P7D found CE-0090 (reproduced; Lean pending); the Dispatcher mirror starts after the Supervisor mirror lands (decision 66, [note](../../raw/project-decisions/2026-11-25-decision-66-dispatcher-after-supervisor.md)). Batch 7.2 **gate PASSED** 2026-11-25 (review batches 16–18): 15/15 FAITHFUL; Supervisor 7 open; Dispatcher 6 open, 2 refuted (CE-0090, CE-0091) ([gate report](phase7-batch2-gate-report.md)). Batch 7.3 started 2026-11-30: tracks H (`Hotswap`, `NonEmptyHotswap`) and A (`AtomicCell`); `Dequeue`, `PQueue`, `MapRef` later. CI defects from batch 7.2 (paranoid export, Lean job time) go to track P7D (decisions 68–69, [batch 7.3 start](../../raw/project-decisions/2026-11-30-phase7-batch3-start.md)). Batch 7.3 **gate PASSED** 2026-12-14 (review batch 19): 10/10 FAITHFUL; Hotswap 5 open, 1 refuted (CE-0100); AtomicCell 4 open ([gate report](phase7-batch3-gate-report.md)). Batch 7.4 started 2026-12-14: tracks D (`Dequeue`, `PQueue`) and M (`MapRef`, first conditions C2–C5 of review batch 19) (decisions 70–71, [note](../../raw/project-decisions/2026-12-14-phase7-batch3-gate-passed.md)). Batch 7.4 **gate PASSED** 2026-12-14 (review batch 20): 18/18 FAITHFUL; 4 refuted (CE-0120, CE-0121 ×2, CE-0130), 14 open. **Phase 7 gate PASSED** 2026-12-14: 78/78 entries FAITHFUL (0 proven, 8 refuted, 70 open) ([gate report](phase7-batch4-gate-report.md)). Phase 8 started 2026-12-14: batch 8.1 = tracks F (review 20 conditions C2–C6) and E (enumerator search over all open entries; Phase 8 candidates of decisions 11, 19, 25) (decisions 72–73, [note](../../raw/project-decisions/2026-12-14-phase7-gate-passed.md)). Track E (2026-12-14): CE-0140 and CE-0141 refuted and reproduced; candidate (b) deliberate; search of all 94 open entries found no new violation ([Phase 8 search](phase8-search.md)). Batch 8.1 **gate PASSED** 2026-12-14 (review batch 21; C1 closed by CI `49321602532` on `e37a72d`, [note](../../raw/project-decisions/2026-12-14-phase8-batch1-gate-c1-closed.md)): 10/10 FAITHFUL; C2–C5 before the Phase 8 gate. Batch 8.2 started 2026-12-14: tracks G (review 21 C2–C5, search of the 8 gap entries) and P (proofs of the strongest open entries) (decisions 74–75, [note](../../raw/project-decisions/2026-12-14-phase8-batch2-start.md)). Track G closed review 21 C2–C5; gap search of 8 entries: no violation. Track P proved `std.Queue.Synchronous.tryHandoff`. Batch 8.2 **gate PASSED** 2026-12-14 (review batch 22; C1 closed by CI `49361513070` on `63f257e`, [note](../../raw/project-decisions/2026-12-14-phase8-batch2-gate-c1-closed.md)): 13/13 FAITHFUL; Phase 8 gate PASS on C1–C3. Batch 8.3 started 2026-12-14: tracks R (review 22 C2–C3, smoke-tool generator repair and reruns) and P2 (proofs, second round) (decisions 76–77, [note](../../raw/project-decisions/2026-12-14-phase8-batch3-start.md)). Track P2 proved `Mutex.lock.seqSpec` and `Semaphore.seqSpec`; track R closed review 22 C2–C3. Batch 8.3 **gate PASS on C1** (review batch 23): 4/5 FAITHFUL, `closedNoRun` HOLLOW (needs a restatement); Phase 8 gate PASS on C1–C4. Batch 8.4 started 2026-12-14: tracks S (review 23 C2–C3) and P3 (proofs, third round) (decisions 78–79, [note](../../raw/project-decisions/2026-12-14-phase8-batch4-start.md)). Track P3 proved `AtomicCell.seqSpec`; track S restated `closedNoRun` and repaired `dispsmoke`/`hssmoke`. Batch 8.4 **gate PASS on C1** (review batch 24): 2/2 FAITHFUL; Phase 8 gate PASS on C1 and C4 (paranoid default check fails: nanoda memory, [note](../../raw/project-decisions/2026-12-15-paranoid-default-failures.md)). Batch 8.5 started 2026-12-15: tracks K (paranoid memory fix) and P4 (two-fiber lemma, queue-family `seqSpec`) (decisions 80–81, [note](../../raw/project-decisions/2026-12-15-phase8-batch5-start.md)). Track K fixed the paranoid memory use (tactic modules out of the default target); track P4 added `MultiFiber.outcomes_of_spec` and closed review 24 N2–N3. Batch 8.5 **gate PASS on C1** (review batch 25): 4/4 FAITHFUL; Phase 8 gate PASS on C1–C3. Batch 8.6 started 2026-12-15: tracks Q (two-fiber queue proofs) and N (new properties) (decisions 82–83, [note](../../raw/project-decisions/2026-12-15-phase8-batch6-start.md)). Track N refuted `parTraverseN.workersFinished` (CE-0142, known upstream PR #4736) and registered `guaranteeCase.unitBracketCase`; track Q proved the root side of the start-then-join harness and hit a free-capacity decoder blocker. Batch 8.6 **gate PASS on C1** (review batch 26): 2/2 FAITHFUL; Phase 8 gate PASS on C1–C3. Batch 8.7 started 2026-12-15: tracks Q2 (abstract queue decoder) and N2 (new properties, second round); hard 20 GB memory cap for local heavy processes (decisions 84–85, [note](../../raw/project-decisions/2026-12-15-phase8-batch7-start.md)). Review 26 C1 closed (CI 49466830391 green on a1ad8c7). C2 closed: run 49405971454 passed 5 of 6 kernels (con-ron hit the 350 min limit); run 49453187738 hit the 180 min export limit. C3 needs sharded heavy paranoid jobs (decision 86, track K2, [note](../../raw/project-decisions/2026-12-15-paranoid-heavy-timeouts.md)). Batch 8.7 merged (track N2: CE-0143; track Q2: queue decoder equations, child segments). Review batch 27: CE-0143 FAITHFUL, `.pos` HOLLOW; batch 8.7 gate PASS on C1–C3. Batch 8.8 = tracks N3 and Q3; K2 continues (decisions 87–88, [note](../../raw/project-decisions/2026-12-15-phase8-batch8-start.md)). Track K2 (2026-12-16): `paranoid-heavy.yml` sharded (matrix build, 7 shard exports with a coverage check, 6 kernels per shard); run 49651455308: build and export fit, 39 of 42 kernel jobs accept, 3 resource limits of single declarations (nanoda on the ACSeq family, con-ron on `MapRefWitness`, leanchecker-paranoid on `MutexSeq.nestedSeg`) go to the user as Q7 ([note](../../raw/project-decisions/2026-12-15-track-k2-sharded-paranoid-heavy.md)). Batch 8.8 merged (track N3: `.pos` restated, D1 and G1 open rows; track Q3: queue segments). Review batch 28: D1, G1 FAITHFUL; `.pos` HOLLOW (always-fatal); batch 8.8 gate PASS on C1–C3. Batch 8.9 = tracks N4 and Q4; K2 review before merge (decisions 89–90, [note](../../raw/project-decisions/2026-12-15-phase8-batch9-start.md)). Review batch 29: `.pos` FAITHFUL (review 28 C2 closed), CE-0144 rows FAITHFUL; batch 8.9 gate PASS on C1–C2. Batch 8.10 = tracks N5 and Q5 (decisions 91–92, [note](../../raw/project-decisions/2026-12-15-phase8-batch10-start.md)). Review batch 30: CE-0145 row FAITHFUL; batch 8.10 gate PASS on C1–C2. Batch 8.11 = tracks Q6 and N6, small track T1 (self-test speed) (decisions 93–94, [note](../../raw/project-decisions/2026-12-15-phase8-batch11-start.md)). Batch 8.11 gate PASS on conditions C1–C2 after review batch 31 (Q6 `std.Queue.Concurrent.seqSpec` proven, N6 CE-0146; both FAITHFUL). Batch 8.12 = tracks Q7 (async queue seqSpec) and N7 (IO-level finalizer and callback robustness) (decisions 95–96, [note](../../raw/project-decisions/2026-12-16-phase8-batch12-start.md)). Batch 8.12 gate PASS on conditions C1–C2 after review batch 32 (N7 CE-0147 `std.Dispatcher.canceledFutureFails` refuted, Q7 `std.Queue.Async.seqSpec` proven; both FAITHFUL). Batch 8.13 = tracks Q8 (`std.Queue.twinSeq`) and N8 (review 32 N2–N4, eighth search round) (decisions 97–98, [note](../../raw/project-decisions/2026-12-16-phase8-batch13-start.md)). Track K2 merged after an independent workflow review (PASS); three heavy kernel jobs wait for the user's answer to Q7. Batch 8.13 gate PASS on conditions C1–C2 after review batch 33 (Q8 `std.Queue.twinSeq` false in the model, stays open; N8 CE-0148 `std.Dequeue.zeroCapacityFifo` refuted, `std.Dispatcher.futureHoldsResult` open; all FAITHFUL). Batch 8.14 = tracks Q9 (ordinary-input `twinSeq` variant) and N9 (review 33 N3, ninth search round) (decisions 99–100, [note](../../raw/project-decisions/2026-12-16-phase8-batch14-start.md)). Batch 8.14 gate PASS on conditions C1–C2 after review batch 34 (Q9 `std.Queue.twinSeq.ordinary` proven; N9 CE-0149 `std.Hotswap.swapReturnsOwn` refuted; all FAITHFUL). Batch 8.15 = tracks Q10 (bounded/dropping twins, next proof) and N10 (Hotswap fixed twin, finalizer throw-vs-raise, tenth search round) (decisions 101–102, [note](../../raw/project-decisions/2026-12-16-phase8-batch15-start.md)). Batch 8.15 gate PASS on conditions C1–C2 after review batch 35 (Q10 `std.Queue.twinSeq.finite` proven; N10 CE-0160 `core.IO.guaranteeCase.finalizerErrorKeepsPrimary` refuted; both FAITHFUL). Batch 8.16 = tracks Q11 (harness-generic coupling core, toward the Dequeue rows) and N11 (review 35 N2, eleventh search round) (decisions 103–104, [note](../../raw/project-decisions/2026-12-16-phase8-batch16-start.md)). Batch 8.16 gate PASS on conditions C1–C2 after review batch 36 (Q11 harness-generic core, theorem types unchanged; N11 CE-0160 bracketCase part; all FAITHFUL). CI heavy audit job hit its 90-minute limit on `dfeefc7`; track T2 fixes it without dropping checks. Batch 8.17 = tracks Q12 (generic child builder and progress) and N12 (review 36 N1, N4, N6, twelfth search round) (decisions 105–106, [note](../../raw/project-decisions/2026-12-16-phase8-batch17-start.md)). Track G (2026-12-14): review 21 C2–C5 closed (CE-0141 facts, fixed twin `RacePairReportFixed`, sensitivity runs, `bodypoll`); search of the 8 gap entries with 4 new tools found no violation ([Phase 8 search](phase8-search.md)). Track P (2026-12-14): ranking of the open entries; `std.Queue.Synchronous.tryHandoff` proven (`syncHandoff_proven`), real library agrees on a FIFO executor; ranks 2–9 open ([Phase 8 proofs](phase8-proofs.md)).
- Phase 6 started 2026-11-10 (user: "start the next phase"). Batch 6.1: tracks G (`guarantee*`/`bracket*`), R (`race`/`both`, leak observation), D (difftest depth to 50,000 for v1 ops). Batch 6.2: `Resource`, `memoize`. Batch 6.3: `parTraverseN`. Decisions 47–52 ([Phase 6 start](../../raw/project-decisions/2026-11-10-phase6-start.md)).
- Phase 6 gate (review batch 10, 2026-11-15): **PASS** with conditions; 25/25 Phase 6 entries FAITHFUL, 3 refutations reproduced ([Phase 6 gate report](phase6-gate-report.md)).
- User answers Q1–Q3 (2026-11-10, [answers](../../raw/project-decisions/2026-11-10-user-answers-q1-q3.md)): monad transformers out of scope; `sorryAx` forbidden; laws judged with the program alone; handles unforgeable (only received handles).
- Phase 3 steps 1–2 (Scala runner) done: [Difftest program format v0](difftest-program-format.md). sbt is not in CI yet.
- Later decisions: generator programs are well-typed (a `TypeError` is a generator bug); `Val` and `IO` stay separate until a combinator needs `IO` in a value.

## Phase map

| # | Phase | Output | Gate | Estimate |
|---|---|---|---|---|
| 0 | Close research gaps | 5 spike notes in the wiki, decisions recorded | User approves the plan and says "start" | 2–4 days |
| 1 | Scaffolding | Directory layout, inventory, registry, audits in CI | CI green with empty registry | 2–3 days |
| 2 | Core model of `IOFiber` | Executable small-step model, scheduler input, fairness, both mask models | Hand examples pass; kernel can evaluate a small run | 3–4 weeks |
| 3 | Difftest harness | Scala runner + Lean `cediff` + driver | 100% agreement, ≥50,000 cases, ≥3 seeds | 2–3 weeks (overlaps 2) |
| 4 | Kernel laws + liveness | Laws and termination under fair schedules, settled | All law rows settled and reviewed | 3–5 weeks |
| 5 | Calibration | Model refutes 3 known open bugs | 3 reproducers print `REPRODUCED`; **user review** | 1–2 weeks |
| 6 | Derived combinators, `Resource` | Mirrors + properties | Rows reviewed FAITHFUL | 3–5 weeks |
| 7 | std structures | Queue first, then the rest | Rows reviewed FAITHFUL | 6–10 weeks |
| 8 | Bug hunt | New bug candidates and records | Each candidate settled | ongoing |
| 9 | Runtime (optional) | `LocalQueue`, `CallbackStack` with a memory model | Separate decision | months |

## Phase 0 — close research gaps (still research; allowed now)

1. **Check the status of the open bugs** #4687, #4627, #4571, #4483, #4697 on `series/3.x` (read-only `gh`). Record fix PRs. A bug that is fixed on `series/3.x` is still a valid calibration target at v3.7.1.
2. **TestControl spike.** Read `testkit/.../TestControl.scala` and `TestContext.scala` at v3.7.1. Answer: can the runner follow a schedule that we choose, or only a seed? Can it log which task ran at each step? This decides the difftest mode (step 3.4).
3. **Kernel-evaluation spike.** A refutation is a concrete counterexample. Its proof must run the model inside the Lean kernel (`decide`, `rfl`, `decide_cbv`), because `native_decide` is forbidden. Build a toy fiber interpreter (fuel, structural recursion), run 2 fibers × 20 steps under `decide`, and measure time and memory. If it is too slow, plan proof by lemmas instead of brute evaluation.
4. **Liveness spike.** Liveness needs infinite schedules. Define a schedule as a stream of choices and a fairness predicate (each runnable fiber is picked infinitely often; each pending cancel is observed eventually). State "terminates" as: for every fair schedule there is a fuel `n` that finishes. Test this statement shape on the toy interpreter from step 3. Read how dejafu and Marlow 2001 treat fairness.
5. **Write the decisions** into the wiki: modeling approach (small-step + scheduler, [Modeling approaches](../semantics/modeling-approaches.md)), untyped `Val`, safety + liveness, both mask models, difftest mode, the fairness definition.
6. **Gate:** user approves this plan and says "start the formalization". Update `AGENTS.md` "Current phase". From here, Phases 1–5 run without a user gate.

## Phase 1 — scaffolding

1. **Layout.**
   - `CatsEffectInLean/Model/` — `Syntax`, `Val`, `Fiber`, `Step`, `Sched`, `Run`.
   - `CatsEffectInLean/Kernel/`, `Std/` — mirrors of derived combinators and std structures.
   - `CatsEffectInLean/Props/` — property definitions only (no proofs, no local notation).
   - `CatsEffectInLean/Proofs/` — `*_proven` / `*_refuted` theorems.
   - `CatsEffectInLean/Registry.lean` — one entry per property: id, inventory rows, `prop`, status, theorem name.
   - `inventory/`, `bugs/`, `difftest/` (sbt), `reproducers/` (scala-cli), `review/`.
2. **Inventory.** Write a script that lists every public method, `IO` constructor, `runLoop` branch and law at v3.7.1 (use `scalex` on `~/Projects/cats-effect`). One row each, status `todo`. Scope: kernel, core `IO`/`IOFiber`/`SyncIO`, std. Runtime rows start as `excluded` with reason `deferred:` and a link to phase 9.
3. **Registry audit** (Lean meta program, run in CI): each registered theorem has type exactly `prop` or `¬prop`; each `modelled` inventory row is named by a registry entry; `#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound`.
4. **CI:** add the registry audit, the inventory check, and later the difftest regression corpus and the reproducer job.
5. **Gate:** CI green; the audit rejects a planted wrong theorem type.

## Phase 2 — core model of `IOFiber`

1. **Syntax.** One inductive with the 26 `IO` constructors in tag order (25 tags 0–24 plus `EndFiber` = -1) (`IO.scala`). Internal tags (`UnmaskRunLoop`, `IOCont.Get`, `EndFiber`) included.
2. **User code as parameters.** `Delay`, `Map`, `FlatMap`, `OnCancel`, async registration and `Ref.modify` functions are values of a `UserFn` type. A `UserFn` can return, raise, read and write `Ref` cells, and complete a callback zero, one or two times. Never a total "always succeeds" function.
3. **Fiber state.** Mirror the `IOFiber` fields: `conts` stack, `objectState`, `finalizers`, `callbacks`, `masks : Nat`, `canceled`, `finalizing`, `outcome`, `suspended`, `resumeTag`.
4. **Second mask model.** A twin fiber state with fresh mask ids per `uncancelable` (as in the scaladoc and PureConc). Same step function shape; only the mask and `poll` branches differ. Difftest both; the escaped-`poll` question is the first comparison.
5. **Step function.** Mirror `runLoop` branch by branch, in the same order, with `path:line` citations. Mirror `shouldFinalize`, `prepareFiberForCancelation`, `succeeded`/`failed` continuation handling, `done`.
6. **Scheduler.** The global state is a fiber soup + `Ref`/`Deferred` cells + virtual clock. The run takes a choice list: which fiber steps next, and whether a pending cancel is observed now. The 512-step read barrier and auto-yield become scheduler choices.
7. **Fairness.** The fairness predicate from spike 0.4 on choice streams. Liveness properties quantify over fair schedules only; safety properties over all schedules.
8. **Concurrency constructors.** `Start`, `RacePair`, `Cede`, `Sleep`, `IOCont`/`Get` with the `ContState` three-way race (callback vs `get` vs cancel), external `cancel` and `join`.
9. **Primitives.** `Ref` and `IODeferred` mirrors.
10. **Run.** Fuel-bounded; "out of fuel" is a separate result. A bounded enumerator gives the set of outcomes over all schedules up to a preemption bound (dejafu style).
11. **Gate:** 30+ hand examples agree with the docs; a 2-fiber program is evaluated by `decide` in the kernel; inventory rows for constructors move to `modelled` only with a registry entry.

## Phase 3 — difftest harness (starts in parallel with 2.4)

1. **Program language.** One JSON AST for test programs, shared by Scala and Lean.
2. **Scala side** (`difftest/`, sbt, CE pinned to 3.7.1, and a second build against `series/3.x`): decode the AST, interpret into real `IO`, run under `TestControl` with a seed, print outcome + observable trace (finalizer order, `Ref` writes, callback calls) as JSON lines.
3. **Generator.** Type-directed and edge-heavy: nested `uncancelable`/`poll`, escaped `poll`, finalizers that raise, callbacks called twice or after cancel, cancel at every boundary, races, `Start` inside `uncancelable`. Measure rule coverage (which `runLoop` branches fire), not line coverage.
4. **Lean side** (`lean_exe cediff`): read cases, then either (a) compute the outcome set and check membership (refinement), or (b) replay the logged schedule and check equality — mode (b) only if spike 0.2 shows the schedule can be logged.
5. **Driver** (Python): run both sides, compare, shrink failures, sort mismatches into the triage bins of [Differential testing](differential-testing.md), save shrunk cases as a CI regression corpus.
6. **Real runtime pass.** Also run on the real `IORuntime` and check refinement only, to catch races `TestControl` hides.
7. **Gate:** 100% agreement on ≥50,000 cases over ≥3 seeds. Each mismatch fixed in the model, never by removing a generator case. Record each model bug found in the wiki.

## Phase 4 — kernel laws (model sanity check)

1. Mirror the derived combinators in `MonadCancel`, `GenSpawn`, `Async`, `Sync`, generic over `F` (operations as parameters, laws as hypotheses), and the `IO` overrides. These are twins.
2. State each law from the law files as outcome-set equivalence over all schedules.
3. Liveness: `join` of a finished fiber returns; `cancel` returns once finalizers finish (backpressure rule); `cede` lets other fibers run; programs without `never`/blocked `async` terminate under every fair schedule.
4. Prove the laws that hold. `onCancelAssociatesOverUncancelableBoundary` is a deliberate violation ([Semantics](../cats-effect/semantics.md)): settle it but mark it intended.
5. Twins: `IO` vs `SyncIO`; derived vs override; `IOFiber` mask counter vs spec mask ids (escaped `poll` question).
6. Smoke-test each statement with Plausible and the difftest before you try a proof.
7. **Gate:** every law row is proven or refuted and reviewed FAITHFUL.

## Phase 5 — calibration on known bugs

1. Mirror `syncStep` (#4687), `Resource.eval` (#4627), Concurrent `Queue.take` + `timeout` (#4571).
2. State the promised property for each, from its Scaladoc.
3. The model must refute each one. If it cannot, the model is too abstract: go back to phase 2 or 3.
4. Write each Scala reproducer; it must print `REPRODUCED <id>` on v3.7.1. Record the `series/3.x` result.
5. Full bug record YAML for each, with `duplicates` pointing to the known issue.
6. **Gate:** 3 refutations reproduced and reviewed. **User review here** (first gate after "start"): metrics, a sample of reviewed rows, and the 3 bug records.

## Phase 6 — derived combinators and `Resource`

1. Order: `bracket*`, `guarantee*`, `race`, `both`, `timeout*`, `memoize`, `parTraverseN`, then `Resource` (`allocated`, `use`, `eval`, `both`, `timeout`, `flatMap` finalizer order).
2. Properties: release runs exactly once when acquire completed; finalizers LIFO and masked; no leaked fiber after `race`/`both`/`timeout`; the four external-cancel rules.
3. **Gate:** rows reviewed FAITHFUL; refutations reproduced.

## Phase 7 — std structures

1. Order by bug density: `Queue` (both implementations, as twins) → `Semaphore` → `Mutex` → `CountDownLatch`, `CyclicBarrier` → `Supervisor` → `Dispatcher` → `Hotswap`, `AtomicCell`, `Dequeue`, `PQueue`, `MapRef`.
2. Properties: no lost element and no lost wakeup under any cancel interleaving; no deadlock; every waiter wakes under fair schedules when its condition holds (liveness); linearizability against a sequential spec; finalizers once; no leaked fiber.
3. The lock-free Async `Queue` is first modelled under sequential consistency. Record this as a model simplification.
4. **Gate:** rows reviewed FAITHFUL.

## Phase 8 — bug hunt (the goal)

1. For each modelled area, collect properties: twins first, then invariants, then Scaladoc sentences.
2. Search for counterexamples with the bounded schedule enumerator before you try a proof. Cheap search first, proof second.
3. Each counterexample: refutation theorem, reproducer on v3.7.1 and `series/3.x`, duplicate search, honest `likelihood` and `maybe_intended`. Never file outside this repository.
4. Each proven property: also test it against the real library.

## Cross-cutting work (every phase)

- **Review.** After each batch, a different agent reviews rows read-only with the MIRROR / PROPERTY / SETTLED rubric and the wrong-function test ([Agent workflow](agent-workflow.md)).
- **Parallel agents.** One module per agent in its own worktree; a merge gate reruns the build, audits, difftest corpus and reproducers.
- **Wiki.** Record findings the same day; lint at the end of each task.
- **Metrics** (report at each gate): reviewed FAITHFUL / in scope, difftest cases and seeds, properties proven / refuted / open, reproduced refutations, false-positive rate, cost.
- **Pre-push checks:** `lake build --wfail`, `check_forbidden.py`, `check_wiki.py`, `lake check`.

## Main risks

| Risk | Effect | Mitigation |
|---|---|---|
| Kernel evaluation too slow for counterexamples | Refutations cannot be checked without `native_decide` | Spike 0.3; small counterexamples; proof by lemmas |
| `TestControl` cannot replay a schedule | Only refinement mode; weaker difftest | Spike 0.2; refinement is still sound |
| Model too abstract | Hollow proofs, no bugs found | Calibration gate (phase 5) |
| Breadth-first drift | Thin rows fail review | Headline metric = reviewed rows only |
| Autonomous run to Phase 5 drifts | Wasted weeks before the user sees it | Weekly metrics note in the wiki; agents stop at any failed gate |
| Liveness proofs over infinite schedules are hard | Phases 2 and 4 take longer | Spike 0.4; fuel-existence statement shape; keep hard ones `open` |
| Lock-free code needs a memory model | Runtime bugs out of reach | Phase 9 is a separate decision |
| Build memory and time grow | Slow CI | `-M8000`, module split, heavy runs on a big machine |

## See Also

- [Lessons for Cats Effect in Lean](lessons-for-cats-effect.md)
- [Agent workflow and review protocol](agent-workflow.md)
- [Differential testing](differential-testing.md)
- [Modeling approaches](../semantics/modeling-approaches.md)
- [Bug history](../cats-effect/bug-history.md)
- [Source layout](../cats-effect/source-layout.md)
- [Lean v4.35.0 toolchain](../lean/toolchain-v4-35.md)
