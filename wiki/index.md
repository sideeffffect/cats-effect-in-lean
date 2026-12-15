# Knowledge Base Index

## methodology

How this project works: synthesis, agent loop, difftest design. Start here.

| Article | Summary | Updated |
|---------|---------|---------|
| [Lessons for Cats Effect in Lean](methodology/lessons-for-cats-effect.md) | Top-level synthesis: what to copy, what is new for CE, order of work | 2026-11-10 |
| [Agent workflow and review protocol](methodology/agent-workflow.md) | Inventory → mirror → difftest → prove/refute → review; rubric; bug records; no upstream filing | 2026-12-15 |
| [Project plan](methodology/project-plan.md) | Step-by-step plan: phases 0–9, gates, risks, user decisions; started 2026-11-10 | 2026-12-14 |
| [Phase 5 gate report](methodology/phase5-gate-report.md) | Gate PASS (review batch 3), user-approved 2026-11-10: 9/9 FAITHFUL, 3 calibration bugs refuted + reproduced, CE-0004, metrics, caveats | 2026-11-10 |
| [Phase 6 gate report](methodology/phase6-gate-report.md) | Draft, review batch 10: gate PASS with conditions; 25/25 Phase 6 entries FAITHFUL (1 proven, 3 refuted, 21 open); CE-0005, CE-0020, CE-0030 reproduced; difftest v2 counts; caveats | 2026-11-15 |
| [Phase 7 batch 7.1 gate report](methodology/phase7-batch1-gate-report.md) | Gate PASSED 2026-11-25 (review batch 15, conditions C2 and C3 closed); 35/35 entries FAITHFUL as statements (0 proven, 1 refuted, 34 open); all 5 batteries complete; CE-0060 reproduced; difftest counts | 2026-11-25 |
| [Phase 7 batch 7.2 gate report](methodology/phase7-batch2-gate-report.md) | Gate PASSED 2026-11-25 (review batch 18; C5 closed, CI green on `2d5ec73`); B2 closed (`std.Dispatcher.noLostSubmission` FAITHFUL: accepted ⇒ ran); 15/15 entries FAITHFUL; both batteries complete | 2026-11-25 |
| [Phase 7 batch 7.3 gate report](methodology/phase7-batch3-gate-report.md) | Gate PASSED 2026-12-14 (review batch 19; C1 closed, CI green on `e9ee862`); 10/10 entries FAITHFUL; CE-0100 refutes `std.Hotswap.noDeadlock`; conditions C2–C5 open (track M) | 2026-12-14 |
| [Phase 7 batch 7.4 gate report and Phase 7 gate](methodology/phase7-batch4-gate-report.md) | Batch 7.4 gate PASSED 2026-12-14 (review batch 20; CI green on `bf2e4a7`); 18/18 FAITHFUL; Phase 7 gate PASSED: 78/78 FAITHFUL (0 proven, 8 refuted, 70 open); conditions C2–C6 open (track F) | 2026-12-14 |
| [Phase 8 search (tracks E, G)](methodology/phase8-search.md) | Batch 8.1 track E: CE-0140 (poll in a finalizer skips finalizers, cancel hangs), CE-0141 (racePair loser error not reported), masked-end Succeeded deliberate; search of all 94 open entries (no new violation); new tools latchsmoke, memosmoke, bracketsmoke, lawsmoke; review batch 21: 10/10 FAITHFUL, batch 8.1 gate PASS on C1 (CI), conditions C2–C5, search claims corrected; batch 8.2 track G: review 21 C2-C5 closed (CE-0141 facts, Lean fixed twin by a scheduler wrapper, latchsmoke/memosmoke wrong functions, bracketsmoke bodypoll), 8 gap entries searched with 4 new tools (fatalsmoke, twinsmoke, ressmoke, mrsmoke): no new violation; review batch 22: 13/13 FAITHFUL, LCG generator limits (C2, C3), Phase 8 gate PASS on C1–C3; batch 8.3 track R: high-bit draws in 7 tools with a printed coverage check, reruns (all inputs drawn, 0 new bugs), Supervisor `closedNoRun` harness defect under restart; review batch 23: `dispsmoke` low-bit defect (`aw = !par`, `n = 1`), batch 8.3 gate PASS on C1, Phase 8 gate PASS on C1–C4; batch 8.4 track S: `closedNoRun` keyed, `dispsmoke` and `hssmoke` high-bit draws with coverage checks, reruns (0 new bugs) | 2026-12-15 |
| [Phase 8 proofs (tracks P, P2, P3, P4)](methodology/phase8-proofs.md) | Batch 8.2 track P: ranking of the 94 open entries (9 ranks, reasons); `std.Queue.Synchronous.tryHandoff` proven (`syncHandoff_proven`, chain of 65/75 states with x free, `step_norm` tactic); review batch 22: FAITHFUL, one scenario. Batch 8.3 track P2: `std.Mutex.lock.seqSpec` and `std.Semaphore.seqSpec` proven for all scripts and schedules (single-fiber schedule lemma, segments over free data, `sym_run` tactic; Semaphore heavy); real library meets both (511 and 5655 scripts, FIFO, TestControl, default runtime; v3.7.1, series/3.x); review batch 23: both P2 rows FAITHFUL (one fiber, no user code). Batch 8.4 track P3: `std.AtomicCell.seqSpec` proven (cede steps, free function ids, cede loop by induction, `sym_run_ac`; heavy); real library meets it (32288 runs); queue-family `seqSpec`/`twinSeq` open (need a two-fiber start-then-join lemma). Batch 8.5 track P4: schedule lemma for any number of fibers (`MultiFiber.outcomes_of_spec`; the single-fiber lemma is a special case); queue rows still need a start-then-join `Spec` instance; `twinSeq` unbounded pair differs at 2^31 - 1 offers in the model and in the Scala code (review batch 25: candidate note); `MultiFiber.Spec` excludes timer programs | 2026-12-15 |
| [Differential testing](methodology/differential-testing.md) | Lean-vs-CE difftest harness, generator, driver, results; v1 ops ≥ 65,960 agreeing cases each; preempt coverage via small runtime thresholds; triage bins | 2026-12-14 |
| [Difftest program format v0](methodology/difftest-program-format.md) | JSON AST v0 (values, ops → exact IO terms, user-fn table, trace events); Scala runner modes replay/testcontrol; commands, limits; v2 ops of the Phase 7 tracks (track H: `hs*`) | 2026-12-14 |
| [Inventory](methodology/inventory.md) | inventory/inventory.csv: columns, scope, exclusion rules, how to regenerate, counts (3,255 rows) | 2026-11-10 |
| [Registry and audit](methodology/registry-and-audit.md) | Registry Entry fields; audit checks exact theorem type, axioms, module prefixes, bug record, inventory cross-check; self-test fixtures; CI | 2026-11-15 |

## cats-effect

Facts about the pinned Cats Effect version, its code, semantics and bugs.

| Article | Summary | Updated |
|---------|---------|---------|
| [Pinned version: v3.7.1](cats-effect/pinned-version.md) | v3.7.1 (2026-08-23, eb0cc25) is the latest stable; pinned | 2026-11-10 |
| [Source layout](cats-effect/source-layout.md) | kernel, laws, IO ADT, IOFiber, runtime, std, PureConc, TestControl | 2026-11-10 |
| [Semantics of CE3](cats-effect/semantics.md) | Cancellation, masking, finalizers, laws; IOFiber vs PureConc; CE-0140, masked-end Succeeded (deliberate), CE-0141 | 2026-12-14 |
| [Bug history](cats-effect/bug-history.md) | Bug classes, open bugs (status on series/3.x checked), recommended first targets | 2026-11-10 |
| [TestControl and schedule replay](cats-effect/testcontrol.md) | TestControl is seed-random only; a scripted EC in IORuntime replays and logs chosen schedules; difftest = replay first, refinement second | 2026-11-10 |
| [IO ADT and fiber state (model data)](cats-effect/io-adt-and-fiber-state.md) | 26 IO constructors in tag order, UserFn/UserEnv, IOFiber fields, conts/resume tags, ContState, counter vs fresh-id mask models, NonFatal facts | 2026-11-10 |
| [Run-loop model (single fiber)](cats-effect/runloop-model.md) | step mirrors IOFiber.runLoop for one fiber; result types; 34 examples by decide +kernel; escaped poll: counter = Canceled (matches CE 3.7.1), spec = Succeeded; escaped poll in a finalizer skips finalizers | 2026-11-10 |
| [Scheduler model (multi-fiber, replay)](cats-effect/scheduler-model.md) | Task-level replay scheduler: ready-list order, IOCont/Get/Cede/Start, _cancel/_join closures, callback race; 15 difftest cases agree with Scala; fixed twins as scheduler wrappers (CE-0141) | 2026-12-14 |
| [Kernel typeclasses model](cats-effect/kernel-typeclasses-model.md) | MonadCancel/GenSpawn ops over abstract F; default-body mirrors; 33 laws as Props with Eqv parameter; IO twin table; unregistered default-instance lemmas | 2026-11-10 |
| [SyncIO and syncStep model](cats-effect/syncio-and-syncstep-model.md) | SyncIO run loop and SyncStep.interpret (G = SyncIO) mirror; syncStepIdentitySyncIO refuted (CE-0001, reproducer case 4) | 2026-11-10 |
| [Resource model and CE-0002](cats-effect/resource-model.md) | Resource ADT + allocatedCase mirror (F = IO), closure-id codec; resourceEvalPreservesUncancelable refuted (CE-0002, reproducer case C); use/both in ResourceUse | 2026-11-10 |
| [guarantee and bracket model, CE-0005](cats-effect/bracket-model.md) | IO#guarantee/guaranteeCase/bracket*/IO.bracketFull + kernel twins mirror; UserEffect.report; difftest v2; bracketFull twin refuted (CE-0005), 4 open | 2026-11-14 |
| [parTraverseN model](cats-effect/partraverse-model.md) | Kernel default parTraverseN with IO ops (no twin), HashSet order as input, difftest op, 8 open properties (closure references, harness counter) with witnesses and smoke; HashSet difftest by refinement; Scala infix-precedence gotcha | 2026-11-15 |
| [Queue and timeout model](cats-effect/queue-model.md) | UnboundedAsyncQueue + IO#timeout/timeoutTo/never mirror; takeTimeoutNoLostElement refuted by the FIFO schedule (CE-0003) | 2026-11-10 |
| [Queue families model (Phase 7)](cats-effect/queue-families-model.md) | Track Q: `Concurrent` (`BoundedQueue`, `DroppingQueue`, `CircularBufferQueue`, `Synchronous`) and `Async` (`BoundedAsyncQueue`, `DroppingAsyncQueue`, `UnboundedAsyncQueue`, sequential consistency) mirrors; queue object = `Val.fn`; difftest v2 `q*` ops; 11 open statements (noLoss, noDup, fifo, noDeadlock, takerLiveness per family; twinSeq) with witnesses, wrong functions, qsmoke 0 violations; review 12: `fifo` FAITHFUL, `Concurrent.takerLiveness` HOLLOW (join outcomes ignored); open item: CE-0121 also hits `Queue.unbounded`; `tryTakeN` mirrored, `noLossTakeN` refuted (review batch 20, C6); syncHandoff proven in Phase 8 | 2026-12-14 |
| [memoize model and CE-0030](cats-effect/memoize-model.md) | IO#memoize = kernel GenConcurrent#memoize mirror (no twin); difftest ops memoize/memoGet; CE-0030 refuted (masked `canceled *> never` hangs a racing get), 2 open | 2026-11-15 |
| [Resource use, allocated, both, and CE-0020](cats-effect/resource-use-both-model.md) | fold/use/allocated/rel2/both mirror (`ResourceUse`), difftest v2 rUse/rAllocated/rBoth (≥51k each), CE-0020 refuted (both skips a release), 3 open; harness privacy by construction (`HarnessPrivacy`, decision 56), satisfiability witnesses; Lib.fields probe check (2 defects fixed); decision 58 harness (Val.fn, S1 gone, S2 clauses); review 9: R1 `REnv` index forgery (HOLLOW) | 2026-11-15 |
| [Semaphore and Mutex model, CE-0060](cats-effect/semaphore-mutex-model.md) | Phase 7 track S: `Semaphore` (lazy cancelation of PR #4648) and `Mutex` (`LockQueue` CLH lock) mirrors, difftest v2 (9 ops, ≥ 51k cases each), 7 open statements with witnesses and smoke, CE-0060 refuted (`count` counts canceled waiters); review 11b: CE-0060 FAITHFUL, both `noDeadlock` entries HOLLOW (fatal `Base.err`); review 12: fatal fixed, `Semaphore.noDeadlock` HOLLOW again (root `Errored` allowed) | 2026-11-15 |
| [race, both and fiber leaks](cats-effect/race-both-model.md) | Kernel-default mirror of race/raceOutcome/both/bothOutcome (no IO twin), leak observation liveRaceChildren, difftest v2 (≥50k per op), 5 open entries, smoke 0 violations | 2026-11-15 |
| [CountDownLatch and CyclicBarrier model](cats-effect/latch-barrier-model.md) | Phase 7 track L (decision 63 battery: all rows break a statement; companion claims awaitCompletes): std.CountDownLatch/CyclicBarrier mirrors (latch object = `Val.fn`), difftest ops cdlNew/cdlRelease/cdlAwait/cbNew/cbAwait (mutation check: 7/7 wrong variants killed), 7 open properties with kernel witnesses, wrong-function tests and smoke; the two cancel races (epoch check needed only for a waiter canceled while suspended); review 11b: 7/7 FAITHFUL as statements | 2026-11-15 |
| [Supervisor model](cats-effect/supervisor-model.md) | Phase 7 track V: `std.Supervisor` mirror (both state kinds, restart path), difftest `supUse`/`supervise`, 7 open statements with kernel witnesses and the decision 63 battery; codec-size lesson; Phase 8 track R: statement 2 false under restart by a harness defect (index, not call); review batch 23: the registered prop has the same per-index cells, HOLLOW until restated; batch 8.4 track S: restated with one key per `supervise` call (keyed program `progK`), kernel witnesses and v9 break, supsmoke 0 violations; batch 8.5 track P4: variant 13 (no `insertResult` gate) breaks part 1 by kernel | 2026-12-15 |
| [AtomicCell model](cats-effect/atomiccell-model.md) | Phase 7 track A: `std.AtomicCell` mirror (`AsyncImpl` and `ConcurrentImpl` twins, `of`/`empty`, 11 operations), difftest `ac*`, 4 open statements with kernel witnesses and the complete decision 63 battery (46 variants); codec-size lesson | 2026-12-14 |
| [MapRef model](cats-effect/mapref-model.md) | Phase 7 track M: `std.MapRef` mirror (4 implementations as twins, 9 factories, 17 operations, `withDefaultValue`), difftest `mr*`, 3 statements: `access.keyIndependent` refuted (CE-0130, likely intended), `seqSpec` and `noLostUpdate` open with kernel witnesses; decision 63 battery (86) | 2026-12-14 |
| [Dispatcher model, CE-0090 and CE-0091](cats-effect/dispatcher-model.md) | Phase 7 track P7D: `std.Dispatcher` mirror on track V's Supervisor (parallel, sequential, await), difftest v2 (5 ops, ≥ 50,425 agreeing cases each over 3 seeds; 4 two-map harness-limit cases), 8 statements (2 refuted: CE-0090 lost submission during release, CE-0091 #3506 regression; 6 open), kernel runs in chunks, battery, twins, smoke; batch 8.4 track S: `dispsmoke` high-bit draws, coverage check, rerun 1000 (0 violations of the open entries) | 2026-12-15 |
| [Hotswap model and CE-0100](cats-effect/hotswap-model.md) | Phase 7 track H: `std.NonEmptyHotswap` and deprecated `std.Hotswap` mirror (hand-folded `Resource`s over the Semaphore and Resource mirrors), difftest v2 (`hsUse`, `hsSwap`, `hsGet`, `hsClear`), 6 statements (1 refuted: CE-0100, `get` after the close keeps its permit, later `swap`/`clear` hangs; 5 open), kernel witnesses, 20-row battery, fixed twin, smoke | 2026-12-14 |
| [Dequeue and PQueue model, CE-0120, CE-0121](cats-effect/dequeue-pqueue-model.md) | Phase 7 track D: `std.Dequeue` (`BankersQueue`) and `std.PQueue` (`BinomialHeap`) mirrors, all methods incl. both ends, `reverse`, batch ops; difftest v2 (`dq*`, `pq*`); 15 statements (3 refuted: CE-0120, `tryOfferFrontN` puts only the head at the front; CE-0121, a canceled `tryTake*N` loses elements, `noLoss` for Dequeue and PQueue; 12 open with kernel witnesses and wrong functions), 88-row battery, fixed twin, smoke | 2026-12-14 |

## semantics

Formal modeling approaches for effect systems and concurrency.

| Article | Summary | Updated |
|---------|---------|---------|
| [Modeling approaches for CE3 in Lean](semantics/modeling-approaches.md) | Small-step + scheduler recommended; ITrees, dejafu, Marlow 2001 compared | 2026-11-10 |
| [Fairness and liveness](semantics/fairness-and-liveness.md) | Schedule = Nat → Choice; Fair/Terminates definitions; CE 512/1024 thresholds; ranking, decide, lasso refutations | 2026-11-10 |
| [Outcome sets, Eqv and the IO laws](semantics/outcome-equivalence.md) | outcomes/Eqv over pick schedules (trace, refs, reports); bounded enumerator + soundness; IO ops without a typed instance; 2 IO laws proven, 2 open; auto-yield finding; decision 58 `Val.fn` and `WF.avail` | 2026-11-15 |
| [Race no-leak invariant and frame lemmas](semantics/race-invariant.md) | Invariant design for the 4 open race leak/winner entries (NL, S, F3, F4, P1/P2, H, C(r)); F1/F1b/F2 frame lemmas proven for all runs; law proven by certificate | 2026-11-10 |

## lean

Lean 4 toolchain facts and proof hygiene.

| Article | Summary | Updated |
|---------|---------|---------|
| [Lean v4.35.0 toolchain](lean/toolchain-v4-35.md) | lake check (+ bwrap/AppArmor failure), vcgen, native_decide axioms, recursion styles | 2026-11-10 |
| [Proof hygiene and agent tooling](lean/proof-hygiene-and-agent-tooling.md) | Forbidden tactics, axiom audit, CI gates (incl. this repo's CI), lean-lsp-mcp, lean4-skills, Plausible; no `import Lean` in the default target (nanoda memory, track K) | 2026-12-15 |
| [Kernel evaluation of the model](lean/kernel-evaluation.md) | Toy spike: decide +kernel for runs/witnesses (5k steps in 6 s), decide_cbv memoizes schedule enumeration; design rules; free variables stop GMP, print closure ids symbolically, keep env abstract (track P, Phase 8); symbolic runs over families: abstract decoders, one-motive rewrites, `Decidable` instances by hypotheses, Meta whnf for matches with free variables, `Elab.async false`, kill the process tree (track P2); `Nat.succ j` not `j + 1`, free ids by hypotheses, loop context unified from the run (track P3) | 2026-12-14 |
| [Certificate checks of closed state sets](lean/certificate-checker.md) | CertP: untrusted BFS generator + linear kernel check (tree replay, edge indices), chunking (EdgesUpTo), cost per state; proves uncancelableRaceNotInherited; refutes a one-sided `acTwin` variant | 2026-12-14 |

## precedents

Other projects that formalized real languages/systems, and the debate around them.

| Article | Summary | Updated |
|---------|---------|---------|
| [python-formalization](precedents/python-formalization.md) | CPython 3.15.2 in Lean by agents; 418 bugs; AGENTS.md + review prompt | 2026-11-10 |
| [julia-in-lean](precedents/julia-in-lean.md) | Julia Base in Lean by agents; 689 bug records; 77 merged PRs; hollow-proof lesson | 2026-11-10 |
| [Formalization precedents](precedents/formalization-precedents.md) | Cedar, K, JSCert, WasmCert, seL4, Csmith, Netsem, SibylFS and more | 2026-11-10 |
| [Community critique](precedents/community-critique.md) | Arguments for/against; fidelity, intent, hollow proofs, maintainer burden | 2026-11-10 |
