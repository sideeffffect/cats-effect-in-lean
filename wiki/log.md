# Wiki Log

## [2026-11-10] init | Wiki initialized

## [2026-11-10] ingest | python-formalization

## [2026-11-10] ingest | julia-in-lean

## [2026-11-10] ingest | Community critique of agent-driven formalization

## [2026-11-10] ingest | Formalization precedents (pre-AI era and industry)

## [2026-11-10] ingest | Pinned Cats Effect version: v3.7.1
- Updated: Cats Effect v3.7.1 source layout
- Updated: Cats Effect bug history and target areas

## [2026-11-10] ingest | Semantics of Cats Effect 3
- Updated: Modeling approaches for CE3 in Lean

## [2026-11-10] ingest | Lean v4.35.0 toolchain facts
- Updated: Proof hygiene and agent tooling for Lean

## [2026-11-10] ingest | Lessons for Cats Effect in Lean
- Updated: Agent workflow and review protocol
- Updated: Differential testing of the Lean model against Cats Effect

## [2026-11-10] lint | 2 issues found, 2 auto-fixed
- Fixed: two raw duplicates (Cedar DRT copy, AWS Lean blog copy) were not referenced; added to Formalization precedents Raw field.
- Report: duplicate raw copies exist across topics (CE3 proposal #634 in raw/cats-effect and raw/effect-semantics; python AGENTS.md in raw/python-formalization and raw/lean-tooling). Kept, since raw/ is immutable.
- Report: open contradiction to watch — Brooker & Desai 2025 says Cedar is "built in Dafny"; the Lean port (RFC 0032, 2023) supersedes it.

## [2026-11-10] ingest | Agent workflow and review protocol (user decision: no bugs outside this repo)
- Updated: Lessons for Cats Effect in Lean
- Updated: Community critique of agent-driven formalization

## [2026-11-10] ingest | Lean v4.35.0 toolchain facts (lake check bwrap/AppArmor diagnosis)

## [2026-11-10] lint | 0 issues found, 0 auto-fixed

## [2026-11-10] ingest | Lean v4.35.0 toolchain facts (bwrap AppArmor setup script)

## [2026-11-10] ingest | Lean v4.35.0 toolchain facts (lake check works after AppArmor fix)

## [2026-11-10] ingest | Proof hygiene and agent tooling for Lean (this repo's CI setup)

## [2026-11-10] lint | 0 issues found, 0 auto-fixed

## [2026-11-10] ingest | Proof hygiene and agent tooling for Lean (CI first runs, module-name gotcha)

## [2026-11-10] ingest | Project plan (draft)
- Created: Project plan
- Updated: Lessons for Cats Effect in Lean

## [2026-11-10] lint | 0 issues found, 0 auto-fixed

## [2026-11-10] ingest | Project plan (user decisions: Val, safety+liveness, both mask models, autonomous to Phase 5)
- Updated: Project plan

## [2026-11-10] lint | 0 issues found, 0 auto-fixed

## [2026-11-10] ingest | Start signal (formalization started)
- Updated: Project plan

## [2026-11-10] ingest | Phase 0 spikes and Phase 1 inventory (5 parallel agents)
- Updated: Bug history (status of #4687, #4627, #4571, #4483, #4697)
- Created: TestControl and schedule replay; Updated: Differential testing, Source layout
- Created: Kernel evaluation of the model; Updated: Lean v4.35.0 toolchain, Modeling approaches
- Created: Fairness and liveness; Updated: Modeling approaches
- Created: Inventory

## [2026-11-10] ingest | Phase 0 decisions
- Updated: Project plan, Inventory (csv gitignore gotcha)

## [2026-11-10] ingest | Phase 1 registry/audit, Phase 2 data model, Phase 3 Scala runner (3 parallel agents)
- Created: Registry and audit; Updated: Agent workflow, Inventory
- Created: IO ADT and fiber state; Updated: Source layout, Project plan (26 constructors, not 25)
- Created: Difftest program format v0; Updated: Differential testing

## [2026-11-10] ingest | Phase 2 single-fiber run loop; Phase 3 Lean decoder and CI (2 parallel agents)
- Created: Run-loop model (single fiber); Updated: IO ADT and fiber state
- Updated: Difftest program format v0 (Lean side), Differential testing
- Updated: Project plan (status, decisions 11–13)

## [2026-11-10] ingest | Scheduler model, difftest generator/driver, kernel typeclasses (3 parallel agents)
- Created: Scheduler model; Updated: Run-loop model
- Updated: Differential testing, Difftest program format v0 (generator, driver, corpus)
- Created: Kernel typeclasses model
- Updated: Project plan (status, decisions 14–17)

## [2026-11-10] ingest | First difftest agreement, calibration reproducers, generator coverage (3 parallel agents)
- Updated: Differential testing, Scheduler model, Difftest program format v0
- Updated: Bug history (calibration section, CE-0001..0003)
- Updated: Project plan (status, decisions 18–21)

## [2026-11-10] ingest | CI fix: sbt class path cache in difftest/run.sh
- Updated: Differential testing

## [2026-11-10] ingest | RacePair/Sleep, enumerator + first IO laws, SyncIO/syncStep (3 parallel agents)
- Updated: Scheduler model, Differential testing, Difftest program format v0
- Created: Outcome sets, Eqv and the IO laws; Updated: Kernel typeclasses model
- Created: SyncIO and syncStep model; Updated: Bug history (CE-0001 refuted in Lean)
- Updated: Project plan (status, decisions 22–25)

## [2026-11-10] ingest | Review batch 1; Resource (CE-0002) and Queue/timeout (CE-0003) refuted in Lean
- Updated: Agent workflow (review log)
- Created: Resource model and CE-0002; Created: Queue and timeout model
- Updated: Bug history (all 3 calibration bugs refuted in Lean)
- Updated: Project plan (status, decisions 26–31)

## [2026-11-10] ingest | Review-1 fixes, difftest v1, idpoll model bug fix
- Updated: Outcome sets and Eqv (WellFormed), SyncIO and syncStep model, Resource model, Queue model, Registry and audit
- Updated: Difftest program format (v1), Differential testing (status, idpoll)
- Updated: Project plan (status, decisions 32–34)

## [2026-11-10] ingest | Review batch 2 (Phase 5 gate failed); decisions 35-39
- Updated: Agent workflow (review log, fixed-twin rule), Project plan

## [2026-11-10] ingest | Review-2 fixes: EqvP, fixed twins, opaque polls, CE-0004
- Updated: Outcome sets and Eqv (EqvP, WellFormed opaque polls), Resource model, SyncIO and syncStep model, Queue model, Bug history (CE-0004)
- Updated: Project plan (decisions 40–43)

## [2026-11-10] ingest | Review batch 3 (gate PASS); CI memory split; Phase 5 gate report
- Created: Phase 5 gate report
- Updated: Agent workflow (review log), Project plan (status, decisions 44–46)

## [2026-11-10] ingest | User answers Q1–Q3
- Updated: Project plan, Inventory (out-of-scope transformers, regeneration hazard), Proof hygiene (sorryAx), Outcome sets and Eqv (law context)

## [2026-11-10] ingest | User approves the Phase 5 gate
- Updated: Phase 5 gate report (approved), Project plan (status: Phase 6 next)

## [2026-11-10] ingest | Phase 6 start: batches and decisions 47-52
- Updated: Project plan (status)

## [2026-11-10] ingest | Phase 6 track R: race, both, leak observation, difftest v2
- Created: race, both and fiber leaks
- Updated: Difftest program format (format v2), Kernel typeclasses model (no twin), Queue and timeout model, Outcome sets (See Also), index

## [2026-11-10] ingest | Track D: difftest depth, timeoutTo mirror, preempt coverage
- Raw: raw/project-decisions/2026-11-10-difftest-depth-track-d-notes.md
- Updated: Differential testing (format-v1 depth table, preempt coverage, CI), Difftest program format (`runtime` field, `timeoutTo` mirrored, UserError 999998 code, idpoll status), Outcome sets and Eqv (preempt vs auto-yield difftest), Phase 5 gate report (caveats 3 and 4 status)

## [2026-11-10] ingest | Phase 6 track G: guarantee, bracket*, CE-0005
- Created: guarantee and bracket model, CE-0005
- Updated: Difftest program format (format v2 ops, failure text of UserError 999998), Resource model (IO#guarantee now mirrored), Kernel typeclasses model (twin results), Bug history (CE-0005)
- Raw: raw/cats-effect/2026-11-10-track-g-bracket-notes.md

## [2026-11-10] ingest | Track G merged with tracks R and D
- Updated: guarantee and bracket model (merged difftest counts, weights, TwinChecks), Difftest program format (one format v2 section; 999998 fix of track D kept, track G Scala text fix dropped)

## [2026-11-10] ingest | Track P: race no-leak invariant design, frame lemmas F1/F2
- Raw: raw/cats-effect/2026-11-10-race-invariant-track-p-notes.md
- Created: Race no-leak invariant and frame lemmas
- Updated: race, both and fiber leaks (why open, 4,441 states), Lean v4.35.0 toolchain (tactic gotchas), Outcome sets (See Also), index

## [2026-11-10] ingest | Phase 6 track M: memoize, CE-0030
- Created: memoize model and CE-0030
- Updated: Bug history (CE-0030, memoize issue history), Difftest program format (ops `memoize`, `memoGet`; `Deferred` and memo handle renumbering)
- Raw: raw/cats-effect/2026-11-10-memoize-track-m-notes.md

## [2026-11-10] ingest | Phase 6 merge notes (orchestration)
- Updated: Agent workflow (orchestration)
## [2026-11-10] ingest | Review batch 4 (13 Phase 6 entries; 2 HOLLOW)
- Updated: Agent workflow (review log: CE-0030 and CE-0005 FAITHFUL; bracket.releaseOnce and guarantee.finalizerOnce vacuous; satisfiability-witness check)
- Raw: raw/project-decisions/2026-11-10-review-batch-4-notes.md

## [2026-11-10] ingest | Decisions 53-54 (satisfiability witness, harness-only markers)
- Updated: Agent workflow



## [2026-11-10] ingest | Track Res: Resource use, allocated, both; CE-0020
- New: Resource use, allocated, both, and CE-0020 (cats-effect/resource-use-both-model.md)
- Updated: Resource model (limits), guarantee and bracket model (MarkersOnly caveat), race and both model (See Also), Bug history (CE-0020), Difftest program format (track Res ops), index
- Raw: raw/cats-effect/2026-11-10-track-res-resource-notes.md

## [2026-11-10] ingest | Track Res merged with track M
- Updated: Resource use, allocated, both (generator weights after the merge)
- Raw: raw/cats-effect/2026-11-10-track-res-merge-m-notes.md
## [2026-11-10] ingest | Phase 6 merge notes (orchestration)
- Updated: Agent workflow (orchestration)
## [2026-11-10] ingest | Review batch 4 (13 Phase 6 entries; 2 HOLLOW)
- Updated: Agent workflow (review log: CE-0030 and CE-0005 FAITHFUL; bracket.releaseOnce and guarantee.finalizerOnce vacuous; satisfiability-witness check)
- Raw: raw/project-decisions/2026-11-10-review-batch-4-notes.md

## [2026-11-10] ingest | Decisions 53-54 (satisfiability witness, harness-only markers)
- Updated: Agent workflow

## [2026-11-10] ingest | Review batch 5 (4 track Res entries; 3 HOLLOW)
- Updated: Agent workflow (review log: CE-0020 HOLLOW as registered, bug real; use.releaseOnce and flatMap.releaseOrder HOLLOW; eval.preservesCancelable FAITHFUL; UserMarkersOnly forgeable through library closures)
- Raw: raw/project-decisions/2026-11-10-review-batch-5-notes.md

## [2026-11-10] ingest | Track R witnesses (decision 53)
- Updated: race, both and fiber leaks (witnesses, decision 54 check, citation fix)

## [2026-11-10] ingest | Reviewer evidence rule
- Updated: Agent workflow

## [2026-11-10] update | Track M follow-up: decisions 53-54, CE-0030 twin family
- Updated: memoize model (satisfiability witnesses, non-forgeable observations, fixed twin on 7 fa)
- Raw: raw/cats-effect/2026-11-10-memoize-track-m-followup-notes.md

## [2026-11-10] ingest | Track Res: review batch 5 fixes (harness names, witnesses)
- Updated: Resource use, allocated, both (harness, files, properties, inventory), guarantee and bracket model (caveat points to HarnessNames), index
- Raw: raw/cats-effect/2026-11-10-track-res-review5-fix-notes.md

## [2026-11-10] ingest | Track G review fixes (review batch 4, decisions 53-54)
- Updated: guarantee and bracket model (restated invariants with harness markers, satisfiability witnesses, smoke with hypotheses), race and both model (GenSpawnLaws citation :146-147)

## [2026-11-10] ingest | Track P round 2: certificate checker, law uncancelableRaceNotInherited proven, F1b
- Raw: raw/lean-tooling/2026-11-10-certificate-checker-track-p-notes.md
- Created: Certificate checks of closed state sets
- Updated: Race no-leak invariant (F1b, law proven), race, both and fiber leaks, Outcome sets (large sets), Kernel evaluation (See Also), index

## [2026-11-10] ingest | Decision 55: heavy proofs lib, heavy registry, heavy CI job
- Raw: raw/project-decisions/2026-11-10-decision-55-heavy-proofs.md
- Updated: Registry and audit (heavy proofs section, self-test), Certificate checks (CI layout)

## [2026-11-14] ingest | Review batch 6 (re-review of 5 track G/Res entries; 5 HOLLOW)
- Updated: Agent workflow (review log, satisfiable-hypotheses note), guarantee and bracket model, Resource use, allocated, both, index
- Raw: raw/project-decisions/2026-11-14-review-batch-6-notes.md

## [2026-11-14] ingest | Decision 56: harness privacy by construction or proof
- Updated: Agent workflow (harness privacy section)
- Raw: raw/project-decisions/2026-11-14-decision-56-harness-privacy.md

## [2026-11-14] ingest | Batch 6.3: parTraverseN
- Created: parTraverseN model
- Updated: Difftest program format (op `parTraverseN`), index
- Raw: raw/cats-effect/2026-11-14-partraverse-notes.md

## [2026-11-14] ingest | Review batch 7: parTraverseN and heavy-proof CI split
- Updated: Agent workflow (review log), Registry and audit (CI split gaps), parTraverseN model (review result), index
- Raw: raw/project-decisions/2026-11-14-review-batch-7-notes.md

## [2026-11-14] update | Review 7: parTraverseN fixes
- Updated: parTraverseN model (HashSet order as input `ho`, no `as.length ≤ 4`, statements 5-7 with a behaviour harness, resultOrder waits for decision 56), Difftest program format, index
- Raw: raw/cats-effect/2026-11-14-partraverse-review7.md
- Smoke `lake exe ptsmoke 100`: 55,980 stopped runs, 0 violations; behaviour tables 120/84/63; all 8 wrong functions break their claim (1000 permits: 72 and 26 runs of 100)

## [2026-11-14] ingest | Decision 57: heavy-proofs required, split into parallel jobs (user answer Q4)
- Updated: Registry and audit (heavy proofs section)
- Raw: raw/project-decisions/2026-11-14-decision-57-required-heavy-checks.md

## [2026-11-14] ingest | Track Res: harness privacy by construction (decision 56)
- Updated: Resource use, allocated, both (harness, files, inventory), guarantee and bracket model (deep captured), Outcome sets (WellFormed Lib), Agent workflow (implementation of decision 56), index
- Raw: raw/cats-effect/2026-11-14-harness-privacy-notes.md

## [2026-11-14] ingest | Track Res: review batch 7 defect D regression (parTraverseN)
- Updated: raw harness privacy note (parTraverseN user function as number field; deep Lib rejects it)
- Raw: raw/cats-effect/2026-11-14-harness-privacy-notes.md

## [2026-11-14] ingest | Track Res: audit check lib-fields, named id-free libraries
- Updated: Registry and audit (check 9 lib-fields), Outcome sets (Lib.idFree), raw harness privacy note (follow-up)
- Raw: raw/cats-effect/2026-11-14-harness-privacy-notes.md

## [2026-11-14] update | parTraverseN: deep Lib and statement 8
- Updated: parTraverseN model (ptLibDeep with ParTraverse.fnFields incl. srcAction codes; defect D closed; statement 8 atMostN with HarnessPrivacy; witness and kernel-checked wrong function), index
- Raw: raw/cats-effect/2026-11-14-partraverse-deep-lib.md

## [2026-11-14] ingest | Review batch 7 fixes for decision 55 (sandbox, derived lists, export scope)
- Raw: raw/project-decisions/2026-11-10-decision-55-heavy-proofs.md (section "Review batch 7 fixes")
- Updated: Registry and audit (heavy job steps, export scope, leanexport gotcha)

## [2026-11-14] ingest | Decision 57 implementation: heavy CI matrix, aggregate heavy-proofs, paranoid by kernel
- Raw: raw/project-decisions/2026-11-14-decision-57-implementation-track-p.md
- Updated: Registry and audit (heavy CI jobs, paranoid matrix)

## [2026-11-14] ingest | Track Res: Lib.fields probe check
- Updated: Resource use/both (probe check, 2 defects fixed), Outcome sets (Lib fields check), index
- Raw: raw/cats-effect/2026-11-14-lib-fields-probe-notes.md


## [2026-11-15] update | parTraverseN: decision 58 closure references, HashSet difftest
- Updated: parTraverseN model (Val.fn fields, TL.start root, statement 8 without UserPrivate, F2/F3 closed, ParTraversePrivacy), Difftest program format (alternatives for the HashSet branch), index
- Raw: raw/cats-effect/2026-11-15-partraverse-decision58.md

## [2026-11-15] ingest | Track Res: decision 58 core (Val.fn closure references)
- Updated: Outcome sets (decision 58 rule), Resource use/both (harness, Private = S2), Bracket model (F1), Registry and audit (check 9 removed), Agent workflow
- Raw: raw/cats-effect/2026-11-15-decision-58-core-notes.md

## [2026-11-15] review | Review batch 8: harness privacy, parTraverseN, heavy CI matrix
- Updated: Agent workflow (review log, harness privacy finding), index
- Raw: raw/project-decisions/2026-11-15-review-batch-8-notes.md
- Review: review/2026-11-15-review-batch-8.md

## [2026-11-15] ingest | Decision 58: separate closure references (user answer)
- Updated: Agent workflow (closure references section)
- Raw: raw/project-decisions/2026-11-15-decision-58-closure-refs.md
- Difftest after decision 58 (generator with 5-input option): `opcount.py --seeds 51 52 --n 30000 --ops parTraverseN --boost tpl_parTraverse=8 tpl_parTraverseCancel=8`: 60,000 cases, all agree; 34,924 use `parTraverseN` (17,465 / 17,459 per seed). Fixed `hashcases/partraverse_hash.jsonl`: 32 agree (3 runs).

## [2026-11-15] review | Review batch 9: decision 58 core, Bracket, Resource, parTraverseN
- Updated: Agent workflow (review log, closure references), Resource use/both (batch 9 finding R1), index
- Raw: raw/project-decisions/2026-11-15-review-batch-9-notes.md
- Review: review/2026-11-15-review-batch-9.md

## [2026-11-15] ingest | Track Res: decision 58 core (Val.fn closure references)
- Updated: Outcome sets (decision 58 rule), Resource use/both (harness, Private = S2), Bracket model (F1), Registry and audit (check 9 removed), Agent workflow
- Raw: raw/cats-effect/2026-11-15-decision-58-core-notes.md

## [2026-11-15] ingest | Heavy CI fixes after run 43651882144 and review batch 8
- Raw: raw/project-decisions/2026-11-14-decision-57-implementation-track-p.md (section "Fixes after CI run 43651882144")
- Updated: Registry and audit (heavy CI fixes)

## [2026-11-15] ingest | Twin checks as a parallel matrix (twin-checks)
- Raw: raw/project-decisions/2026-11-14-decision-57-implementation-track-p.md (section "Twin checks as a matrix")
- Updated: Registry and audit (twin layout)

## [2026-11-15] update | Twin matrix: combining-module rule, real-runner timings
- Raw: raw/project-decisions/2026-11-14-decision-57-implementation-track-p.md (twin section: combining modules, CI run 43682566345, lean job without cache, paranoid all green)
- Updated: Registry and audit (twin layout, critical path)

## [2026-11-15] ingest | Track Res: review batch 9 R1 (REnv table references), wrong-function tests, W1
- Updated: Resource use/both, Outcome sets
- Raw: raw/cats-effect/2026-11-15-review9-r1-notes.md

## [2026-11-15] update | Race and Memoize source codes as references
- Updated: race-both model, memoize model (decision 58 source references; regressions), registry notes
- Raw: raw/cats-effect/2026-11-15-race-memoize-source-refs.md

## [2026-11-15] ingest | Branch protection on main (decision 57 step 4)
- Updated: Registry and audit (required checks)
- Raw: raw/project-decisions/2026-11-15-branch-protection-set.md
- Memory (RSS sampled every 2 s, local): MemoizeFixedParts max 5.50 GiB (FamFixedCedeCanceled2A); RaceLawChunks4 8.29 GiB after the change and 8.30 GiB with the old Race.lean (unchanged by this change); ResourceEvalFixedParts/Fixed_childJoin 8.40 GiB (not touched here). RSS includes mapped .olean files.

## [2026-11-15] update | Phase 6 gate: reproducers re-run
- CE-0005, CE-0020, CE-0030: reproducers re-run on v3.7.1 and series/3.x (de84c01f76b2, head unchanged since 2026-09-28): last line REPRODUCED on both; fixed copies of CE-0020/CE-0030 do not reproduce (0 seeds, 0/200). Bug records: output and duplicate queries (no new upstream issue or PR).

## [2026-11-15] review | Review batch 10: R1 fix, Race/Memoize source references, Phase 6 gate
- Created: Phase 6 gate report (draft; gate PASS with conditions)
- Updated: Agent workflow (review log), Project plan (Phase 6 gate line), index
- Raw: raw/project-decisions/2026-11-15-review-batch-10-notes.md
- Review: review/2026-11-15-review-batch-10.md

## [2026-11-15] update | Review batch 10 low items (D1, D3, D4)
- D1: Memoize registry notes, Props doc and memoize model: user code can run fa again through its own cell (source `.ref k`), as Scala can by recursion; no claim breaks (the counter is cell 0, never given to user code).
- D3: CE-0005 and CE-0030 status comments name the review verdicts (batch 4; batch 8 witness check; batch 10). Stale memoLib doc fixed.
- D4: inventory rows kernel.Resource.both, use, fold are `modelled` through the refuted CE-0020 entry kernel.Resource.both.releaseOnce (FAITHFUL, batch 10).

## [2026-11-15] ingest | Phase 6 gate passed; Phase 7 starts
- Updated: Phase 6 gate report (conditions met), Project plan (Phase 6 status), AGENTS.md current phase
- Raw: raw/project-decisions/2026-11-15-phase6-gate-passed.md

## [2026-11-15] ingest | Phase 7 start: tracks Q, S, L (decisions 59-62)
- Updated: Project plan (Phase 7 status)
- Raw: raw/project-decisions/2026-11-15-phase7-start.md

## [2026-11-15] ingest | Phase 7 track Q: Queue families mirror, difftest, statements
- Created: Queue families model (cats-effect/queue-families-model.md)
- Updated: Difftest program format (format v2 track Q ops), Differential testing (track Q section), Queue and timeout model (See Also), index
- Raw: raw/cats-effect/2026-11-15-queue-track-q-notes.md, raw/cats-effect/2026-11-15-queue-track-q-results.md

## [2026-11-15] ingest | Phase 7 track S: Semaphore and Mutex mirrors, difftest, 8 statements, CE-0060
- Created: Semaphore and Mutex model (cats-effect/semaphore-mutex-model.md)
- Updated: Difftest program format (track S ops), Bug history (CE-0060), parTraverseN model (See Also; `rankOrder` gap), index
- Raw: raw/cats-effect/2026-11-15-semaphore-mutex-track-s-notes.md

## [2026-11-15] ingest | Track L: CountDownLatch and CyclicBarrier (Phase 7)
- Created: CountDownLatch and CyclicBarrier model (cats-effect/latch-barrier-model.md)
- Updated: Differential testing (format v2 ops of track L, mutation check)
- Raw: raw/cats-effect/2026-11-15-track-l-latch-barrier-notes.md

## [2026-11-15] review | Review batch 11a: track Q (Queue)
- Created: review/2026-11-15-review-batch-11a.md
- Updated: Agent workflow and review protocol (review log, raw link)
- Raw: raw/project-decisions/2026-11-15-review-batch-11a-notes.md

## [2026-11-15] lint | Review batch 11b: Phase 7 tracks S and L
- 15 entries. HOLLOW: `std.Semaphore.noDeadlock`, `std.Mutex.lock.noDeadlock` (a fatal `Base.err` stops the run with `Summary.fatal`: false for every implementation). FAITHFUL: CE-0060 `std.Semaphore.count.atRest`; as statements the other 5 track S and all 7 track L entries.
- Updated: Agent workflow (review log), Semaphore and Mutex model (review result), CountDownLatch and CyclicBarrier model (review result), index
- Raw: raw/project-decisions/2026-11-15-review-batch-11b-notes.md
- Review: review/2026-11-15-review-batch-11b.md

## [2026-11-15] update | parTraverseN difftest: rankOrder fix (track S case g61-9094)
- Updated: parTraverseN model (HashSet ghost list `all`, order input `ho all xs`), Difftest program format (rankOrder by index in `all`)
- Raw: raw/cats-effect/2026-11-15-partraverse-rankorder-fix.md
- Hash cases (33, with `pth-regress-g61-9094`): agree in 3 runs. `opcount.py --seeds 61 62 63 --n 20000 --boost tpl_sem=20 tpl_mutex=0`: 60,000 cases, all agree (g61-9094 included); parTraverseN 4,240, semNew 54,499, semAcquireN 29,725, semReleaseN 42,346, semPermit 37,377.

## [2026-11-15] ingest | Track Q: fixes after review batch 11a
- Updated: Queue families model (fifo per remover, takerLiveness QuietBlock, D1-D5, merged-generator difftest)
- Raw: raw/cats-effect/2026-11-15-queue-review11a-fixes.md

## [2026-11-15] update | Track S: review batch 11b fixes (H1, W1, L2, L4)
- Updated: Semaphore and Mutex model (noDeadlock statements restated: not blocked + join records; W1 wrong function; twin docstring; citation)
- Raw: raw/cats-effect/2026-11-15-semaphore-mutex-review11b-fixes.md

## [2026-11-15] review | Review batch 12: re-review of the 11a/11b fixes and the parTraverseN rankOrder change
- Created: review/2026-11-15-review-batch-12.md
- Updated: Agent workflow and review protocol (review log, rule on join outcomes and "not blocked"); Queue families model; Semaphore and Mutex model; parTraverseN model
- Raw: raw/project-decisions/2026-11-15-review-batch-12-notes.md
- Result: 24 of 26 Phase 7 entries FAITHFUL; HOLLOW: std.Queue.Concurrent.takerLiveness (H3), std.Semaphore.noDeadlock (H2); 8 parTraverseN statements stay FAITHFUL

## [2026-11-15] ingest | Decision 63: wrong-function battery per structure
- Updated: Agent workflow (wrong-function battery section)
- Raw: raw/project-decisions/2026-11-15-decision-63-wrong-function-battery.md

## [2026-11-15] update | parTraverseN boosted difftest on the new model
- Seeds 81-83 (30,000 each, parTraverseN boosted): 90,000 cases, all agree; 52,428 parTraverseN. The 2 unsupported cases of drive check are the old testcontrol cases two-fibers-tc-seed1/2 (decision 15), not new.
- Raw: raw/cats-effect/2026-11-15-partraverse-boosted-difftest.md

## [2026-11-15] update | Track L: decision 63 battery
- Updated: CountDownLatch and CyclicBarrier model (battery table, companion claims, harness guard)
- Raw: raw/cats-effect/2026-11-15-track-l-decision63-battery.md

## [2026-11-15] update | Track S: review batch 12 (H2, W2) and the decision-63 battery
- Updated: Semaphore and Mutex model (noDeadlock: Succeeded or fatal; battery table, 38 kernel rows)
- Raw: raw/cats-effect/2026-11-15-semaphore-mutex-review12-battery.md

## [2026-11-15] ingest | Track Q: review batch 12 H3 fix, SeqSpec, decision 63 battery
- Updated: Queue families model (join outcomes in TakerLiveness, SeqSpec entries, battery, FailureSignal rows)
- Raw: raw/cats-effect/2026-11-15-queue-review12-battery.md

## [2026-11-15] review | Review batch 13: decision-63 batteries, batch 7.1 changes
- Created: review/2026-11-15-review-batch-13.md
- Updated: Agent workflow and review protocol (review log, battery rules), Queue families model, Semaphore and Mutex model, CountDownLatch and CyclicBarrier model
- Raw: raw/project-decisions/2026-11-15-review-batch-13-notes.md

## [2026-11-15] update | Track S: review batch 13 (L3 factory rows, O1 reads under contention)
- Updated: Semaphore and Mutex model (FIFO root reads available/count under contention; battery 46 rows)
- Raw: raw/cats-effect/2026-11-15-semaphore-mutex-review13.md

## [2026-11-15] ingest | Track Q: Synchronous tryTake handoff (decision 63 gap closed)
- Updated: Queue families model (statement 8, battery table complete)
- Raw: raw/cats-effect/2026-11-15-queue-sync-trytake-handoff.md

## [2026-11-15] ingest | Track Q: review batch 13 follow-ups (G1 tryOffer handoff, battery on all classes, factory rows)
- Updated: Queue families model
- Raw: raw/cats-effect/2026-11-15-queue-review13-battery.md

## [2026-11-15] update | Track L: review batch 13 fixes (H4, L4)
- Updated: CountDownLatch and CyclicBarrier model (apply battery rows, restated awaitCompletes, noDeadlock claims, v3.7.1 runs on battery inputs)
- Raw: raw/cats-effect/2026-11-15-track-l-review13-fix.md

## [2026-11-15] review | Review batch 14: batch 7.1 fixes after batch 13, Phase 7 batch 7.1 gate
- Created: Phase 7 batch 7.1 gate report (draft; gate FAIL, blocker B1: Semaphore try-operation honest drop)
- Updated: Agent workflow and review protocol (review log), index
- Raw: raw/project-decisions/2026-11-15-review-batch-14-notes.md
- Review: review/2026-11-15-review-batch-14.md

## [2026-11-15] ingest | Track Q: review batch 14 C1 (honest drops of tryOffer/tryTake on all classes)
- Updated: Queue families model
- Raw: raw/cats-effect/2026-11-15-queue-review14-honest-drops.md

## [2026-11-15] update | Track S: batch 7.1 gate review items (B1 sequential specs, C3-C5)
- Updated: Semaphore and Mutex model (statements 9, 10; honest-drop battery rows; CE-0060 re-run)
- Raw: raw/cats-effect/2026-11-15-semaphore-mutex-review14.md

## [2026-11-15] review | Review batch 15: re-check of the Phase 7 batch 7.1 gate
- Updated: Phase 7 batch 7.1 gate report (gate PASS, open conditions C2 CI, C3 independent CE-0060 re-run; 35/35 FAITHFUL; all batteries complete)
- Updated: Agent workflow and review protocol (review log), index
- Raw: raw/project-decisions/2026-11-15-review-batch-15-notes.md
- Review: review/2026-11-15-review-batch-15.md

## [2026-11-15] ingest | CE-0060 independent re-run (track L, gate C3)
- Updated: bug record CE-0060 (output: v3.7.1 and series/3.x de84c01 re-run, both REPRODUCED)
- Raw: raw/project-decisions/2026-11-15-ce0060-rerun-track-l.md

## [2026-11-25] ingest | Phase 7 batch 7.1 gate passed
- Updated: methodology/phase7-batch1-gate-report.md (C2 closed, gate PASSED), methodology/project-plan.md, index.md
- Raw: raw/project-decisions/2026-11-25-phase7-batch1-gate-passed.md

## [2026-11-25] ingest | Phase 7 batch 7.2 start (decisions 64–65)
- Updated: methodology/project-plan.md
- Raw: raw/project-decisions/2026-11-25-phase7-batch2-start.md

## [2026-11-25] update | Review 15 low notes N1–N3 fixed
- Updated: methodology/phase7-batch1-gate-report.md (Semaphore docstring cites S:41-43; registry note marks the 585-script check as evaluation only; battery table names tryPermit as not mirrored)

## [2026-11-25] ingest | Track P7D: Dispatcher structure, CE-0090
- Created: cats-effect/dispatcher-model.md
- Updated: index.md
- Raw: raw/cats-effect/2026-11-25-track-p7d-dispatcher-notes.md
- Bug: bugs/CE-0090.yaml, reproducers/CE-0090/Repro.scala (REPRODUCED on v3.7.1 and series/3.x)

## [2026-11-25] ingest | Track P7D merged; decision 66 (Dispatcher mirror after Supervisor)
- Updated: methodology/project-plan.md
- Raw: raw/project-decisions/2026-11-25-decision-66-dispatcher-after-supervisor.md
## [2026-11-25] ingest | Phase 7 track V: Supervisor model
- Created: cats-effect/supervisor-model.md
- Updated: methodology/difftest-program-format.md, methodology/differential-testing.md, cats-effect/latch-barrier-model.md, index.md
- Raw: raw/cats-effect/2026-11-25-track-v-supervisor-notes.md

## [2026-11-25] ingest | Track P7D part 2: Dispatcher mirror, difftest, properties, CE-0091 (decision 66)
- Updated: cats-effect/dispatcher-model.md (rewritten), cats-effect/bug-history.md, methodology/difftest-program-format.md, methodology/differential-testing.md, lean/kernel-evaluation.md (long runs in chunks), index.md
- Raw: raw/cats-effect/2026-11-25-track-p7d-mirror-notes.md, raw/cats-effect/2026-11-25-track-p7d-cpus-shim.md
- Bugs: bugs/CE-0090.yaml (lean set), bugs/CE-0091.yaml (new; reproducer reproducers/CE-0091/Repro.scala: REPRODUCED on v3.7.1, series/3.x, series/3.7.x)

## [2026-11-25] update | difftest: identity hashes all equal (-XX:hashCode=2); Dispatcher Cpus shim
- Updated: cats-effect/dispatcher-model.md, methodology/differential-testing.md, methodology/difftest-program-format.md
- Raw: raw/cats-effect/2026-11-25-track-p7d-identity-hash.md

## [2026-11-25] ingest | Track P7D merged (CE-0090, CE-0091 refuted in Lean); decision 67 (difftest JVM hashCode=2)
- Updated: methodology/differential-testing.md
- Raw: raw/project-decisions/2026-11-25-decision-67-jvm-hashcode.md

## [2026-11-25] review | Review batch 16: Phase 7 batch 7.2 gate (Supervisor, Dispatcher)
- Created: Phase 7 batch 7.2 gate report (draft; gate FAIL, blocker B1 `std.Dispatcher.noLostSubmission` HOLLOW; 14/15 FAITHFUL; batteries complete; conditions C1-C5)
- Updated: Agent workflow and review protocol (review log), index
- Raw: raw/project-decisions/2026-11-25-review-batch-16-notes.md
- Review: review/2026-11-25-review-batch-16.md

## [2026-11-25] update | Review 16 condition C3 withdrawn
- C3 asked to set 13 linked `todo` rows to `modelled`. `lake exe audit` rejects it: a row is `modelled` only through a proven or refuted entry; these rows link only to `open` entries (registry-and-audit rule from the review-1 fixes). The rows stay `todo`. C3 is a review error, not a defect.
- Updated: methodology/phase7-batch2-gate-report.md

## [2026-11-25] update | Review 16 condition C3 fixed
- Updated: inventory (13 std.Supervisor.* / std.Dispatcher.* rows with registry links: todo -> modelled)

## [2026-11-25] update | Track P7D: review batch 16 B1 fix (noLostSubmission), C4 recorded
- Updated: cats-effect/dispatcher-model.md (review 16 section: B1 fix, C4 open item)
- Raw: raw/cats-effect/2026-11-25-track-p7d-review16-b1.md

## [2026-11-25] update | Inventory: review 16 C3 reverted (13 rows back to todo)
- The 13 rows of C3 link only to `open` entries; the heavy audit (`lake exe audit_heavy`) requires a `proven` or `refuted` entry for a `modelled` row ("status modelled, but no named registry entry is proven or refuted", 13 errors). Rows set back to `todo`; the gate is not changed. Open question for the reviewer: C3 needs a proven/refuted entry per row, or the rule changes (user decision).

## [2026-11-25] update | Track P7D: review 16 C1 difftest run (121,500 cases, all agree, final harness)
- Updated: cats-effect/dispatcher-model.md

## [2026-11-25] review | Review batch 17: Phase 7 batch 7.2 gate re-check (FAIL, B2)
- Added: review/2026-11-25-review-batch-17.md; raw/project-decisions/2026-11-25-review-batch-17-notes.md
- Updated: methodology/phase7-batch2-gate-report.md, methodology/agent-workflow.md (review log line)
- B1 fix correct as far as it goes (join, `accepted`, R32 kernel fact, twin 32), but `noLostSubmission` is still false for every Dispatcher with `c = IO.canceled` (B2). C1, C2 met; N3 closed; C3 withdrawal confirmed; C4 open; C5 on the B2 commit.

## [2026-11-25] update | Track P7D: review batch 17 B2 fix (noLostSubmission over accepted submissions)
- Updated: cats-effect/dispatcher-model.md
- Raw: raw/cats-effect/2026-11-25-track-p7d-review17-b2.md

## [2026-11-25] review | Review batch 18: noLostSubmission after B2 (FAITHFUL); batch 7.2 gate PASS on C5
- Updated: methodology/phase7-batch2-gate-report.md, methodology/agent-workflow.md, index.md
- Raw: raw/project-decisions/2026-11-25-review-batch-18-notes.md
- `accepted j = true → status j = 2` is the DP:130-133 promise; `accepted` exact for both submission kinds; refutation exact (R32); twin 32 (R33), witness (R34) correct; "always reject" broken by the `awaitDrains` companion (`awaitDrains_v1`). Gate PASS; C5 (CI green on `022a6a5`) for the orchestrator.

## [2026-11-25] update | Review 18 low note fixed
- Updated: cats-effect/dispatcher-model.md (only R10, R12, R13 changed when R10–R14 were regenerated)

## [2026-11-25] ingest | Phase 7 batch 7.2 gate passed
- Updated: methodology/phase7-batch2-gate-report.md (C5 closed), methodology/project-plan.md, index.md
- Raw: raw/project-decisions/2026-11-25-phase7-batch2-gate-passed.md

## [2026-11-30] ingest | Phase 7 batch 7.3 start (decisions 68–69)
- Updated: methodology/project-plan.md
- Raw: raw/project-decisions/2026-11-30-phase7-batch3-start.md

## [2026-11-30] ingest | Phase 7 track A: AtomicCell model
- Created: cats-effect/atomiccell-model.md
- Updated: methodology/differential-testing.md, methodology/difftest-program-format.md, index.md
- Raw: raw/cats-effect/2026-11-30-track-a-atomiccell-notes.md
## [2026-11-30] update | Decision 69 CI defects (track P7D): paranoid export scope, main-job time
- Updated: lean/proof-hygiene-and-agent-tooling.md
- Raw: raw/project-decisions/2026-11-30-p7d-ci-defects.md

## [2026-11-30] update | Paranoid export defect: strict fix with explicit export roots (track P7D)
- Updated: lean/proof-hygiene-and-agent-tooling.md (relaxed scope check reverted; export roots)
- Raw: raw/project-decisions/2026-11-30-p7d-paranoid-export-roots.md

## [2026-11-30] update | Partial `_unsafe_rec` constants in the heavy root export (track P7D)
- Updated: lean/proof-hygiene-and-agent-tooling.md (no recursive `def` in heavy modules; ModuleAxioms guard)
- Raw: raw/project-decisions/2026-11-30-p7d-paranoid-partial-constants.md

## [2026-11-30] ingest | Track H: Hotswap mirror, difftest, statements, CE-0100
- Created: cats-effect/hotswap-model.md
- Updated: methodology/difftest-program-format.md (track H ops), index.md
- Raw: raw/cats-effect/2026-11-30-track-h-hotswap-notes.md
- Decision (track H): inventory rows `std.Hotswap.apply`, `std.Hotswap.create` were `excluded` ("trivial: deprecated shim"); `create` builds its own `swap` (`nes.swap(next.map(_.some)) *> get.use(_.get.pure[F])`), so they are mirrored and now `modelled` with the other 9 rows (settled by the refuted entry `std.Hotswap.noDeadlock`).
- Difftest model bug fixed: `raise` is an `Error` node (7 of 1,500 cases had `steps` one off).

## [2026-11-30] update | Track H: difftest results, CE-0100 scenario D
- Updated: cats-effect/hotswap-model.md (final-harness run: 86,700 cases agree; per-op counts; default-mix rule of `tpl_hs`; CE-0100 scenario D)
- Raw: raw/cats-effect/2026-11-30-track-h-hotswap-notes.md
- CE-0100 priority low → medium: a `get` concurrent with the close hangs the release (default runtime 20/20; a fixed copy 0/40). Found because the self-test bound on blocked outcomes failed.

## [2026-11-30] update | Decision 69 closed (CI evidence)
- Raw: raw/project-decisions/2026-11-30-decision-69-closed.md
- Main Lean job: 10.9 min (run 46352887847). Heavy paranoid run 46395044722 on `9a3bbcc`: all 6 kernels pass. The gate-relaxing scope fix was rejected; the strict root-export fix and the partial-constant fix were applied.

## [2026-12-14] review | Review batch 19: Phase 7 batch 7.3 (tracks H, A); gate PASS on C1
- Updated: cats-effect/hotswap-model.md, cats-effect/atomiccell-model.md (Raw link to the review notes), index.md
- Raw: raw/project-decisions/2026-12-14-review-batch-19-notes.md
- Review: review/2026-12-14-review-batch-19.md (commit `e9ee862`)
- 10 of 10 entries FAITHFUL (Hotswap: 5 open, `noDeadlock` refuted by CE-0100; AtomicCell: 4 open); `swapOrder` and `implTwin` low strength. Batteries complete (20 and 46 rows). No blockers.
- Default mix of `tpl_hs`: no violation (cases agreed; removed for the unchanged self-test bound). Scenario D of CE-0100: Scala evidence only, the harness cannot express it. `Hotswap.apply`/`create` modelled: justified. `implTwin`: companion not named, no one-sided wrong-function row (C2).
- Conditions: C1 CI green on `e9ee862` incl. heavy-proofs (track A); C2 `implTwin` companion and one-sided refutation; C3 CE-0100 yaml text and 0/40 control; C4 golden case for scenario D; C5 wiki priority text and `swapOrder` note.

## [2026-12-14] update | Phase 7 batch 7.3 gate passed; batch 7.4 started
- Created: methodology/phase7-batch3-gate-report.md
- Updated: methodology/project-plan.md, index.md
- Raw: raw/project-decisions/2026-12-14-phase7-batch3-gate-passed.md
- C1 closed: CI run 49198772255 on `e9ee862` success (one apt-get setup failure, rerun green). 10/10 FAITHFUL.
- Decisions 70–71: batch 7.4 tracks D (`Dequeue`, `PQueue`) and M (`MapRef`; first C2–C5 of review batch 19).

## [2026-12-14] ingest | Review batch 19 conditions C2-C5 (track M, decision 71)
- Raw: raw/project-decisions/2026-12-14-review-batch-19-conditions-c2-c5-notes.md
- Updated: cats-effect/atomiccell-model.md (C2: companions, one-sided variant, kernel refutation by certificate), cats-effect/hotswap-model.md (C3 control 39/40 vs 0/40, C4 golden cases hsD-*, C5 priority medium), lean/certificate-checker.md, index.md
- Code: Std/AtomicCell.lean (`oneSided` variants), Proofs/Phase7/AtomicCellTwin{,Cert}.lean (HeavyProofs), tools/CertGen/AtomicCellTwin.lean, Registry/RegistryHeavy notes, bugs/CE-0100.yaml, reproducers/CE-0100/ControlD.scala, difftest/cases/track_h_hotswap*.jsonl, ci.yml (N1)

## [2026-12-14] ingest | Track M: MapRef mirror, difftest, statements, CE-0130
- Raw: raw/cats-effect/2026-12-14-track-m-mapref-notes.md
- Created: cats-effect/mapref-model.md
- Updated: methodology/difftest-program-format.md (ops `mr*`, user fns 10-14, See Also), cats-effect/atomiccell-model.md (See Also), index.md
- Code: Std/MapRef.lean, Props/Phase7/MapRef.lean, Proofs/Phase7/MapRef{Defs,Access,BatteryA,BatteryB,Witness}.lean, Registry (3 entries), RegistryHeavy, lakefile, inventory, bugs/CE-0130.yaml, reproducers/CE-0130/

## [2026-12-14] update | Track M: MapRef difftest counts and self-test time
- Updated: cats-effect/mapref-model.md (144,000 of 144,000 agree, seeds 131-133, each op at least 54,346; self-test time 53.7-70.2 s under load; `choices` as a fold for the heavy-module check)
- Code: Registry note of std.MapRef.seqSpec (difftest counts)

## [2026-12-14] ingest | Phase 7 track D: Dequeue, PQueue, CE-0120
- Created: cats-effect/dequeue-pqueue-model.md
- Updated: methodology/differential-testing.md (format v2, track D), index.md
- Raw: raw/cats-effect/2026-12-14-track-d-dequeue-pqueue-notes.md
- Mirrors `Std/Dequeue.lean` (ns 120), `Std/PQueue.lean` (ns 122); harness and 13 statements (ns 124). CE-0120 refuted (`tryOfferFrontN`), reproduced on v3.7.1 and series/3.x. Battery 88 rows (HeavyProofs).

## [2026-12-14] ingest | Track D: CE-0121 (canceled tryTakeN loses elements)
- Updated: cats-effect/dequeue-pqueue-model.md (CE-0121 section, statements 3b, 10b), cats-effect/bug-history.md, index.md
- Raw: raw/cats-effect/2026-12-14-track-d-ce0121-notes.md
- Found by the smoke test `dqsmoke`. `dqNoLoss`, `pqNoLoss` refuted (`Proofs/Phase7/DequeueTakeN.lean`); restated without `tryTake*N`. Reproduced on v3.7.1 and series/3.x; `Queue.unbounded[IO]` also affected. Lesson: background runs stop at 2 h; `opcount.py` prints counts only at the end.

## [2026-12-14] update | Track D difftest counts
- Updated: methodology/differential-testing.md (section "Format v2, track D", raw links, See Also), cats-effect/dequeue-pqueue-model.md (counts table), index.md
- 180,000 generated cases agree (seeds 1-3, model of commit 31e3366); minimum per op 62,707 (dqTakeFront).

## [2026-12-14] update | Track D: merge with track M, Queue tryTakeN gap
- Merged origin/main (track M, 37f176f) into track D; both sides kept. `gen.py`: pqueue name base 130000 → 140000 (MapRef uses 130000).
- Added: raw/cats-effect/2026-12-14-track-d-queue-trytaken-gap.md
- Updated: cats-effect/queue-families-model.md (open item: CE-0121 also affects `Queue.unbounded`; the model has no `tryTakeN`), cats-effect/dequeue-pqueue-model.md (name bases, link), index.md

## [2026-12-14] review | Review batch 20: Phase 7 batch 7.4 (tracks D, M); gate PASS on C1
- Review: review/2026-12-14-review-batch-20.md (commit `039be08`)
- Raw: raw/project-decisions/2026-12-14-review-batch-20-notes.md
- Updated: cats-effect/dequeue-pqueue-model.md (review section, Raw link), cats-effect/mapref-model.md (CE-0130 deliberate, 4-key limit, Raw link), methodology/agent-workflow.md (batch 20 line), index.md
- 18 of 18 entries FAITHFUL (Dequeue 9, PQueue 6, MapRef 3; 4 refuted: CE-0120, CE-0121 x2, CE-0130); `queueTwin` low strength. Batteries complete (58, 30, 86). C2–C5 of review batch 19 closed. No blockers.
- Conditions: C1 CI green on `039be08` incl. heavy-proofs; C2 CE-0121 record (maybe_intended, priority, Lean fixed twin); C3 `queueTwin` variant and one-sided refutation; C4 CE-0130 as doc gap of deliberate behaviour; C5 MapRef `Invariant` rows `todo`; C6 `Queue.unbounded` `tryTakeN` in track Q.

## [2026-12-14] update | CI setup: tolerate a failing third-party apt source
- Raw: raw/project-decisions/2026-12-14-ci-apt-microsoft-403.md
- `apt-get update` failed 3 times on a 403 from packages.microsoft.com (runs 49198772255, 49255562424). The setup steps now continue after a failed update; the bubblewrap install and the AppArmor setup must still succeed.

## [2026-12-14] update | Phase 7 batch 7.4 gate and Phase 7 gate passed; Phase 8 started
- Created: methodology/phase7-batch4-gate-report.md
- Updated: methodology/project-plan.md, index.md
- Raw: raw/project-decisions/2026-12-14-phase7-gate-passed.md
- C1 closed: CI run 49268801975 on `bf2e4a7` success. Batch 7.4: 18/18 FAITHFUL. Phase 7: 78/78 FAITHFUL (0 proven, 8 refuted, 70 open).
- Decisions 72–73: Phase 8 batch 8.1 = tracks F (review 20 C2–C6) and E (enumerator search; candidates of decisions 11, 19, 25).

## [2026-12-14] update | Review batch 20: conditions C2-C6 closed (track F)
- Added: raw/project-decisions/2026-12-14-review-batch-20-conditions-c2-c6-notes.md
- Updated: cats-effect/dequeue-pqueue-model.md (fixed twin variant 70, `twin_oneSided`, statement 14, CE-0121 priority low), cats-effect/queue-families-model.md (`tryTakeN` mirror, `std.Queue.noLossTakeN` refuted, op `qTryTakeN`), cats-effect/mapref-model.md (C4, C5 done), cats-effect/semantics.md (CE-0130 as a contested point, deliberate), lean/certificate-checker.md (DequeueTwin result), index.md
- C2 CE-0121 low, maybe_intended possible, `DequeueTakeNFixed`; C3 `DqQueueTwinV`, certificate of 1,085 states; C4 CE-0130 kind `doc`; C5 rows `todo`; C6 `qNoLossTakeN_refuted`, reproducer covers `Queue.unbounded`.

## [2026-12-14] update | Queue tryTakeN difftest (review batch 20, C6)
- Added: raw/cats-effect/2026-12-14-queue-trytaken-difftest.md
- Updated: cats-effect/queue-families-model.md (counts), methodology/differential-testing.md, methodology/difftest-program-format.md (op `qTryTakeN`), index.md
- 63,000 of 63,000 cases agree (seeds 11-13); `qTryTakeN` in 50,469 agreeing cases.

## [2026-12-14] update | Phase 8 batch 8.1, track E: search and candidates
- Created: methodology/phase8-search.md
- Updated: cats-effect/semantics.md (CE-0140, masked-end Succeeded deliberate, CE-0141), methodology/project-plan.md, index.md
- Raw: raw/project-decisions/2026-12-14-phase8-track-e-notes.md
- CE-0140 (poll in a finalizer: remaining finalizers skipped, outside cancel hangs) and CE-0141 (racePair loser error never reported) refuted and reproduced (v3.7.1, series/3.x). Candidate (b) deliberate.
- Search of all 94 open entries with 14 tools (4 new: latchsmoke, memosmoke, bracketsmoke, lawsmoke): no new violation; 8 entries without a tool (gap).

## [2026-12-14] review | Review batch 21: Phase 8 batch 8.1 gate (tracks F, E)
- Added: review/2026-12-14-review-batch-21.md, raw/project-decisions/2026-12-14-review-batch-21-notes.md
- Updated: methodology/phase8-search.md (factual corrections: per-seed bounds of qsmoke/dqsmoke, sensitivity of latchsmoke/memosmoke, bracketsmoke distinct inputs, qsmoke pre-merge run has no effect, #3151 closed), methodology/agent-workflow.md (review log; bug kinds `doc` vs `doc-mismatch`), index.md
- 10/10 FAITHFUL (0 proven, 7 refuted, 3 open). Batch 20 C2-C6 closed. Gate batch 8.1: PASS on C1 (CI green on `e37a72d`). C2-C5 (CE-0141 record and fixed twin, search sensitivity runs, `*.noPoll` middle class) before the Phase 8 gate.

## [2026-12-14] ingest | Phase 8 batch 8.2 start
- Added: raw/project-decisions/2026-12-14-phase8-batch2-start.md (decisions 74–75)
- Updated: methodology/project-plan.md (Phase 8 status: batch 8.1 gate PASS on C1; batch 8.2 = tracks G and P), index.md

## [2026-12-14] ingest | Phase 8 batch 8.1 gate: C1 closed
- Added: raw/project-decisions/2026-12-14-phase8-batch1-gate-c1-closed.md
- Updated: methodology/project-plan.md (batch 8.1 gate PASSED: CI `49321602532` on `e37a72d` green)

## [2026-12-14] update | Phase 8 batch 8.2, track G: review 21 C2-C5 and gap search
- Added: raw/project-decisions/2026-12-14-phase8-track-g-notes.md, raw/project-decisions/2026-12-14-phase8-track-g-logs.md
- Updated: methodology/phase8-search.md (C2–C5 section, gap-search table, gotchas), cats-effect/scheduler-model.md (fixed twins as scheduler wrappers; surprise 4 triaged), cats-effect/semantics.md (CE-0141 likely intended, fixed twin), methodology/project-plan.md, index.md
- C2 CE-0141 facts (#3151 closed 2022-09-24, feature commit 1b503eeda7, maybe_intended "Likely"); C3 `Proofs/Phase8/RacePairReportFixed.lean` (TwinChecks); C4 latchsmoke/memosmoke wrong functions; C5 bracketsmoke `bodypoll`, `*.noPoll` notes corrected.
- Gap search: 4 new tools (twinsmoke, ressmoke, mrsmoke, fatalsmoke), 8 entries, no violation, no new bug.

## [2026-12-14] ingest | Phase 8 batch 8.2 track P: ranking and proof of tryHandoff
- Added: raw/project-decisions/2026-12-14-phase8-track-p-ranking.md, raw/project-decisions/2026-12-14-phase8-track-p-proof-notes.md, methodology/phase8-proofs.md
- Updated: lean/kernel-evaluation.md (free variables stop GMP; symbolic closure ids; abstract env; Elab.async false), cats-effect/queue-families-model.md (syncHandoff proven), methodology/phase8-search.md (See Also), index.md
- `std.Queue.Synchronous.tryHandoff` proven (`syncHandoff_proven`); real library meets it on a FIFO executor (v3.7.1, series/3.x). Ranks 2-9 open; Mutex seqSpec note names the missing invariant.

## [2026-12-14] review | Review batch 22: Phase 8 batch 8.2 gate and Phase 8 gate
- Added: review/2026-12-14-review-batch-22.md, raw/project-decisions/2026-12-14-review-batch-22-notes.md
- Updated: methodology/phase8-search.md (CE-0141 candidate text current; bracketsmoke drawn inputs 484/528; LCG limits; pureUse guard is an out-of-domain input), methodology/phase8-proofs.md (review verdict), methodology/agent-workflow.md (review log), index.md
- 13/13 FAITHFUL (1 proven, 1 refuted, 11 open). Batch 21 C2-C5 closed. Batch 8.2 gate PASS on C1 (CI on b0f9695). Phase 8 gate PASS on C1-C3 (bracketsmoke input fix and rerun; schedule generator fix in 7 tools and reruns).

## [2026-12-14] ingest | Phase 8 batch 8.3 start
- Added: raw/project-decisions/2026-12-14-phase8-batch3-start.md (decisions 76–77)
- Updated: methodology/project-plan.md (batch 8.2 gate PASS on C1; Phase 8 gate PASS on C1–C3; batch 8.3 = tracks R and P2)

## [2026-12-14] ingest | Phase 8 batch 8.2 gate: C1 closed
- Added: raw/project-decisions/2026-12-14-phase8-batch2-gate-c1-closed.md
- Updated: methodology/project-plan.md (batch 8.2 gate PASSED: CI `49361513070` on `63f257e` green)

## [2026-12-14] ingest | Phase 8 batch 8.3 track P2: std.Mutex.lock.seqSpec proven
- Added: raw/project-decisions/2026-12-14-phase8-track-p2-mutex-proof-notes.md
- Updated: methodology/phase8-proofs.md (track P2 method: single-fiber schedule lemma, segments, sym_run; real-library check of mutexSeqSpec; ranking row 2 proven; limits)
- Updated: lean/kernel-evaluation.md (new section: symbolic runs over families)
- Updated: index.md

## [2026-12-14] ingest | Phase 8 batch 8.3 track P2: std.Semaphore.seqSpec proven
- Added: raw/project-decisions/2026-12-14-phase8-track-p2-semaphore-proof-notes.md
- Updated: methodology/phase8-proofs.md (Semaphore segments, ranking row 3 proven, real-library check of semSeqSpec, costs)
- Updated: lean/kernel-evaluation.md (hypotheses decide branches; Meta whnf for a match with a free variable)
- Updated: index.md

## [2026-12-14] ingest | Phase 8 batch 8.3 track R (search repair)
- Added: raw/project-decisions/2026-12-14-phase8-track-r-notes.md, raw/project-decisions/2026-12-14-phase8-track-r-logs.md
- Updated: methodology/phase8-search.md (track R section: high-bit draws, schedule check, reruns, LCG limit marked fixed, gotchas), cats-effect/supervisor-model.md (closedNoRun harness defect under restart)
- Review batch 22 C2 (bracketsmoke inputs: 847/847 and 924/924 drawn) and C3 (7 tools: 1278-1382 preemption patterns, old 4) done; reruns 0 violations except Supervisor closedNoRun (13, restart, harness defect, no bug record)

## [2026-12-14] review | Review batch 23: Phase 8 batch 8.3 gate and Phase 8 gate
- Added: review/2026-12-14-review-batch-23.md, raw/project-decisions/2026-12-14-review-batch-23-notes.md
- Updated: methodology/phase8-search.md (dispsmoke and hssmoke draw limits), methodology/phase8-proofs.md (review verdict), cats-effect/supervisor-model.md (closedNoRun verdict: registered prop uses per-index cells, HOLLOW until restated), methodology/agent-workflow.md (review log), index.md
- 4 FAITHFUL (2 proven: Mutex.lock.seqSpec, Semaphore.seqSpec; 2 open), 1 HOLLOW (Supervisor.closedNoRun). Review 22 C2-C3 closed. Batch 8.3 gate PASS on C1 (CI on b559317). Phase 8 gate PASS on C1-C4 (closedNoRun restatement; dispsmoke fix and rerun; paranoid runs recorded).

## [2026-12-14] ingest | Phase 8 batch 8.4 start
- Added: raw/project-decisions/2026-12-14-phase8-batch4-start.md (decisions 78–79)
- Updated: methodology/project-plan.md (batch 8.3 gate PASS on C1; Phase 8 gate PASS on C1–C4; batch 8.4 = tracks S and P3)

## [2026-12-15] ingest | Phase 8 batch 8.4 track P3: std.AtomicCell.seqSpec proven
- Added: raw/project-decisions/2026-12-15-phase8-track-p3-atomiccell-proof-notes.md
- Updated: methodology/phase8-proofs.md (track P3 section: cede steps, free function ids, cede loop by induction, profiles, layout; ranking 4a proven, 4b open; real-library check of acSeqSpec; limits: two-fiber lemma missing for the queue family)
- Updated: lean/kernel-evaluation.md (new section: symbolic runs with user functions and cede)
- Updated: index.md

## [2026-12-15] ingest | Phase 8 batch 8.4, track S (review batch 23 C2, C3; hssmoke draw)
- Added: raw/project-decisions/2026-12-15-phase8-track-s-notes.md, raw/project-decisions/2026-12-15-phase8-track-s-logs.md
- Updated: cats-effect/supervisor-model.md (closedNoRun restated with one key per supervise call), cats-effect/dispatcher-model.md (dispsmoke repaired draws, rerun), methodology/phase8-search.md (track S section, limits marked fixed, seed-multiplier gotcha), index.md
- C2: keyed program progK; kernel closedNoRun_sat, closedNoRun_sat_accepted, closedNoRun_v9; supsmoke 6000 11000000 v0: 0 violations (old per-index form 13). C3: dispsmoke 1000 13000000 v0: all (par, aw, n) triples, 0 violations of open entries. hssmoke 400 13000000 v0: 0; variant 19 1/200, variant 11 0/200. No new bug.

## [2026-12-15] review | Review batch 24: Phase 8 batch 8.4 gate and Phase 8 gate
- Added: review/2026-12-15-review-batch-24.md, raw/project-decisions/2026-12-15-review-batch-24-notes.md
- Updated: methodology/phase8-proofs.md (twinSeq plan needs a halting run per side; review verdict), cats-effect/supervisor-model.md (keyed closedNoRun FAITHFUL; part 1 wrong function by reading only), methodology/agent-workflow.md (review log), index.md
- 2 FAITHFUL (proven: AtomicCell.seqSpec; open: Supervisor.closedNoRun restated). Review 23 C1-C3 closed, C4 open and tightened. Batch 8.4 gate PASS on C1 (CI on 6ec2b33). Phase 8 gate PASS on C1 and C4.

## [2026-12-15] ingest | Paranoid default failures; Phase 8 batch 8.5 start
- Added: raw/project-decisions/2026-12-15-paranoid-default-failures.md, raw/project-decisions/2026-12-15-phase8-batch5-start.md (decisions 80–81)
- Updated: methodology/project-plan.md (batch 8.4 gate PASS on C1; Phase 8 gate PASS on C1, C4; batch 8.5 = tracks K and P4)

## [2026-12-15] ingest | Track K: paranoid workflow, nanoda memory (review batch 23 C4)
- Added: raw/project-decisions/2026-12-15-track-k-paranoid-nanoda-memory.md
- Updated: lean/proof-hygiene-and-agent-tooling.md (new section: no `import Lean` in the default target; `fuelFix` for tactic recursion in heavy modules)
- Updated: methodology/phase8-proofs.md (SyncHandoff and MutexSeqSpec modules are heavy)
- Updated: index.md

## [2026-12-15] ingest | Phase 8 batch 8.5, track P4: review 24 N2/N3, multi-fiber schedule lemma
- Added: raw/project-decisions/2026-12-15-phase8-track-p4-notes.md
- Updated: methodology/phase8-proofs.md (track P4 section: `MultiFiber.outcomes_of_spec`, non-vacuity `outcomes_of_good_via_spec`, `MStep` toolkit; limits: start-then-join `Spec` instance missing, `twinSeq` unbounded pair at 2^31 - 1 offers), cats-effect/supervisor-model.md (variant 13, `closedNoRun_v13`, SupervisorWitness 6:11)
- Index: phase8-proofs and supervisor-model entries updated
- Merged track K (8e5ffce) early; MultiFiber moved to HeavyProofs and heavyModules (imports SingleFiber, heavy since track K)

## [2026-12-15] review | Review batch 25: Phase 8 batch 8.5 gate (tracks K, P4) and Phase 8 gate
- Added: review/2026-12-15-review-batch-25.md, raw/project-decisions/2026-12-15-review-batch-25-notes.md
- Updated: methodology/phase8-proofs.md (MultiFiber timer limit, N1; twinSeq unbounded pair is a Scala code-level difference, candidate note, N2), methodology/agent-workflow.md (review log line)
- Index: phase8-proofs entry updated
- Verdicts: 4 rows FAITHFUL; track K not a gate weakening; batch 8.5 PASS on C1; Phase 8 gate PASS on C1-C3

## [2026-12-15] ingest | Phase 8 batch 8.6 start
- Added: raw/project-decisions/2026-12-15-phase8-batch6-start.md (decisions 82–83)
- Updated: methodology/project-plan.md (batch 8.5 gate PASS on C1; Phase 8 gate PASS on C1–C3; batch 8.6 = tracks Q and N)

## [2026-12-15] ingest | Phase 8 batch 8.6 track Q (root side of start-then-join)
- Added: raw/project-decisions/2026-12-15-phase8-track-q-notes.md
- Updated: methodology/phase8-proofs.md (track Q section: JoinRoot theorems, tools, open parts, twinSeq reproducer memory), lean/kernel-evaluation.md (msym_run, msym_eq, projection blockers, parse workaround), index.md

## [2026-12-15] ingest | Phase 8 batch 8.6 track N: new candidates
- Added: raw/project-decisions/2026-12-15-phase8-track-n-notes.md (7 candidates ranked; CE-0142; N4 smoke; vacuous WellFormed found)
- Updated: methodology/phase8-search.md (track N section, gotchas), cats-effect/partraverse-model.md (CE-0142), cats-effect/bracket-model.md (guaranteeCase as unit.bracketCase), cats-effect/semantics.md (N3, N5 deliberate; CE-0142), index.md

## [2026-12-15] ingest | Phase 8 batch 8.6 track Q continuation (child side probe)
- Added: raw/project-decisions/2026-12-15-phase8-track-q-continuation-notes.md
- Updated: methodology/phase8-proofs.md (child offer with free frame works for cap 1; free capacity blocks the decoder: blocker), index.md

## [2026-12-15] review | Review batch 26: Phase 8 batch 8.6 gate (tracks N, Q) and Phase 8 gate
- Added: review/2026-12-15-review-batch-26.md, raw/project-decisions/2026-12-15-review-batch-26-notes.md
- Updated: methodology/phase8-proofs.md (JoinRoot root entry fixed, fiber table [g, c]; child probe scratch-only), methodology/agent-workflow.md (review log line)
- Index: phase8-proofs and agent-workflow entries updated
- Verdicts: 2 new rows FAITHFUL (CE-0142 refuted, known upstream PR #4736; guaranteeCase as unit.bracketCase open); batch 8.6 PASS on C1; Phase 8 gate PASS on C1-C3

## [2026-12-15] ingest | Phase 8 batch 8.7 start
- Added: raw/project-decisions/2026-12-15-phase8-batch7-start.md (decisions 84–85)
- Updated: methodology/project-plan.md (batch 8.6 gate PASS on C1; Phase 8 gate PASS on C1–C3; batch 8.7 = tracks Q2 and N2; hard memory cap)

## [2026-12-15] ingest | Paranoid heavy timeouts (review 26 C1, C2)
- Added: raw/project-decisions/2026-12-15-paranoid-heavy-timeouts.md (decision 86)
- Updated: methodology/project-plan.md (C1 closed by CI 49466830391; C2 closed with per-kernel results; C3 needs sharded heavy paranoid jobs, track K2)
## [2026-12-15] ingest | Phase 8 batch 8.7, track N2 (new candidates, second round)
- Added: raw/project-decisions/2026-12-15-phase8-track-n2-notes.md (candidate list T1, T2, D1, G1, R1, S1, A1; CE-0143; smoke logs)
- Updated: methodology/phase8-search.md (track N2 section, gotcha on virtual time), cats-effect/queue-model.md (CE-0143 section; outdated `timeoutTo` open point marked), cats-effect/semantics.md (#4488 and CE-0143), index.md
- New: bugs/CE-0143.yaml, reproducers/CE-0143, Props/Proofs Phase8 TimeoutUncancelable, tools/TimeoutSmoke (`lake exe tosmoke`), spikes/timeout-uncancelable

## [2026-12-15] lint | after track N2
- check_wiki.py run; see the commit

## [2026-12-15] ingest | Phase 8 batch 8.7, track Q2: queue decoder and child segments
- Added: raw/project-decisions/2026-12-15-phase8-track-q2-notes.md
- Updated: methodology/phase8-proofs.md (track Q2 section), lean/kernel-evaluation.md (queue decoder and child segments), index.md

## [2026-12-15] review | Review batch 27: Phase 8 batch 8.7 gate (tracks N2, Q2)
- Added: review/2026-12-15-review-batch-27.md, raw/project-decisions/2026-12-15-review-batch-27-notes.md
- Verdicts: `core.IO.timeoutTo.uncancelableNoFallback` FAITHFUL (refuted, CE-0143); `core.IO.timeoutTo.uncancelableNoFallback.pos` HOLLOW (open; "always error" meets "token 0"); queue `seqSpec` notes accurate, last verdicts stand
- Gate batch 8.7: PASS on C1 (CI on a1af71d), C2 (fix the `.pos` statement before a proof), C3 (paranoid runs on a commit with a1af71d); review 26 C1, C2 closed
- Updated: methodology/phase8-search.md (verdicts, citations `IO.scala:840`, `GenTemporal.scala:86`, `:121`, safety-claim gotcha), methodology/phase8-proofs.md (Q2 frame limits), methodology/agent-workflow.md (review log), cats-effect/queue-model.md (CE-0143 verdicts, citations), index.md

## [2026-12-15] ingest | Phase 8 batch 8.7 gate and batch 8.8 start
- Added: raw/project-decisions/2026-12-15-phase8-batch8-start.md (decisions 87–88)
- Updated: methodology/project-plan.md (review 27: batch 8.7 gate PASS on C1–C3; batch 8.8 = tracks N3 and Q3; K2 continues)

## [2026-12-15] ingest | Phase 8 batch 8.8, track N3
- Added: raw/project-decisions/2026-12-15-phase8-track-n3-notes.md (own work: C2 restatement of the `.pos` row, citation fixes, candidates D1 and G1, smoke and real-library counts)
- Added: cats-effect/deferred-model.md (D1: `core.IODeferred.completeOnceWakesAll`, open)
- Updated: cats-effect/queue-model.md (`.pos` restated with `SourceOutcome`, wrong functions, tosmoke counts), cats-effect/bracket-model.md (G1: `core.IO.guarantee.unitBracket`, open), methodology/phase8-search.md (track N3 section, three gotchas), index.md

## [2026-12-15] ingest | Phase 8 batch 8.8, track Q3: exact blocking states, queue segments, frame problem
- Added: raw/project-decisions/2026-12-15-phase8-track-q3-notes.md
- Updated: methodology/phase8-proofs.md (Track Q3 section, See Also), lean/kernel-evaluation.md (autoImplicit trap, `intMax` evaluation, `¬ P` for stuck `decide`), index.md

## [2026-12-15] ingest | Review batch 28: Phase 8 batch 8.8 gate (tracks N3 and Q3)
- Added: raw/project-decisions/2026-12-15-review-batch-28-notes.md, review/2026-12-15-review-batch-28.md
- Updated: cats-effect/queue-model.md (`.pos` still HOLLOW: always-fatal wrong function), cats-effect/deferred-model.md (Review section: D1 FAITHFUL), cats-effect/bracket-model.md (G1 FAITHFUL), methodology/phase8-search.md (verdicts, gotcha on skipped summary kinds), methodology/phase8-proofs.md (Q3 verdict, fixed parts, plan additions), methodology/agent-workflow.md (review log line), index.md

## [2026-12-15] ingest | Phase 8 batch 8.8 gate and batch 8.9 start
- Added: raw/project-decisions/2026-12-15-phase8-batch9-start.md (decisions 89–90)
- Updated: methodology/project-plan.md (review 28: batch 8.8 gate PASS on C1–C3; batch 8.9 = tracks N4 and Q4; K2 review before merge)

## [2026-12-15] ingest | Phase 8 batch 8.9 track Q4 (family chains)
- Added: raw/project-decisions/2026-12-15-phase8-track-q4-notes.md
- Updated: methodology/phase8-proofs.md (Track Q4 section: family chains, cuts, remaining gap), lean/kernel-evaluation.md (family chains and `fsym_run`), index.md

## [2026-12-15] ingest | Phase 8 batch 8.9, track N4: `.pos` fatal part, IOLocal, CE-0144
- Added: raw/project-decisions/2026-12-15-phase8-track-n4-notes.md, cats-effect/iolocal-model.md
- Updated: methodology/phase8-search.md (batch 8.9 track N4 section, 2 gotchas), cats-effect/queue-model.md (C2 done), cats-effect/semantics.md (`Local` has no `try`), methodology/difftest-program-format.md (`local*` ops, `uncaught` outcome), cats-effect/deferred-model.md (D1 citation), index.md

## [2026-12-15] ingest | Review batch 29: Phase 8 batch 8.9 gate (tracks N4 and Q4)
- Added: raw/project-decisions/2026-12-15-review-batch-29-notes.md, review/2026-12-15-review-batch-29.md
- Updated: cats-effect/queue-model.md (`.pos` FAITHFUL), cats-effect/iolocal-model.md (Review section: CE-0144 rows FAITHFUL, run-stop limit, namespace 154 split), methodology/phase8-search.md (verdicts, gate, lesson on uncaught), methodology/phase8-proofs.md (Q4 verdict, coupling preconditions), methodology/agent-workflow.md (review log line), index.md

## [2026-12-15] ingest | Phase 8 batch 8.9 gate and batch 8.10 start
- Added: raw/project-decisions/2026-12-15-phase8-batch10-start.md (decisions 91–92)
- Updated: methodology/project-plan.md (review 29: batch 8.9 gate PASS on C1–C2; batch 8.10 = tracks N5 and Q5); bugs/CE-0144.yaml (review 29 N1 citation: `IOLocalLens` at `IOLocal.scala:315-343`)

## [2026-12-15] ingest | Phase 8 batch 8.10, track Q5 (queue seqSpec: frame forms, coupling design)
- Added: raw/project-decisions/2026-12-15-phase8-track-q5-notes.md
- Updated: methodology/phase8-proofs.md (Track Q5 section), lean/kernel-evaluation.md (frame forms and `fsym_step`), index.md

## [2026-12-15] ingest | Phase 8 batch 8.10, track N5: user-code call audit, CE-0145
- Added: raw/project-decisions/2026-12-15-phase8-track-n5-audit.md, raw/project-decisions/2026-12-15-phase8-track-n5-notes.md
- Updated: cats-effect/resource-use-both-model.md (CE-0145 section, `rThrow` difftest counts), methodology/phase8-search.md (batch 8.10 track N5 section, strict-argument gotcha), methodology/difftest-program-format.md (`rThrow`), cats-effect/iolocal-model.md and cats-effect/resource-model.md (See Also), index.md

## [2026-12-15] ingest | Review batch 30: Phase 8 batch 8.10 gate (tracks N5 and Q5)
- Added: raw/project-decisions/2026-12-15-review-batch-30-notes.md, review/2026-12-15-review-batch-30.md
- Updated: cats-effect/resource-use-both-model.md (review verdict; corrected: the PR #4630 twin uses `poll(F.unit) >>`, not `F.defer`; site `:507-510`), methodology/phase8-search.md (verdict, gate, lesson on narrow antecedents), methodology/phase8-proofs.md (Q5 verdict, superseded Q4 chains), methodology/agent-workflow.md (review log line), index.md

## [2026-12-15] ingest | Phase 8 batch 8.10 gate and batch 8.11 start
- Added: raw/project-decisions/2026-12-15-phase8-batch11-start.md (decisions 93–94)
- Updated: methodology/project-plan.md (review 30: batch 8.10 gate PASS on C1–C2; batch 8.11 = tracks Q6, N6, T1), methodology/phase8-search.md (audit X3 also at `Resource.scala:509` and `mapK`)

## [2026-12-15] ingest | Track T1: faster difftest self-test
- Added: raw/project-decisions/2026-12-15-track-t1-selftest-speed.md (profile, changes, hash evidence, timings)
- Updated: methodology/differential-testing.md (self-test time; section "Self-test speed, track T1"), index.md

## [2026-12-15] ingest | Track T1 gate check (decision 94)
- Added: raw/project-decisions/2026-12-15-track-t1-gate-check.md (PASS; residual risk: hang timeout under load fails loudly)
- Updated: .github/workflows/ci.yml comment (self-test about 30 s)

## [2026-12-15] ingest | Phase 8 track Q6: std.Queue.Concurrent.seqSpec proven
- Added: raw/project-decisions/2026-12-15-phase8-track-q6-notes.md
- Updated: methodology/phase8-proofs.md (Track Q6 section), lean/kernel-evaluation.md (coupling proof findings), cats-effect/queue-families-model.md (status), index.md

## [2026-12-15] ingest | Phase 8 batch 8.11 track N6: CE-0145 follow-ups, CE-0146, new candidates
- Added: raw/project-decisions/2026-12-15-phase8-track-n6-notes.md (follow-up probe table, CE-0146, difftest, task 2 probe)
- Updated: cats-effect/resource-use-both-model.md (CE-0146 section, files, property row, difftest), methodology/phase8-search.md (track N6 section, two gotchas), methodology/difftest-program-format.md (`rGuaranteeCase`), cats-effect/resource-model.md (link title), index.md

## [2026-12-16] ingest | run.sh class-path lock (fix of a T1 race in CI)
- Added: raw/project-decisions/2026-12-16-run-sh-classpath-lock.md (CI run 49663838712: concurrent sbt starts in run.sh; fix with flock)
- Updated: methodology/differential-testing.md (T1 paragraph), index.md
## [2026-12-16] ingest | Review batch 31: Phase 8 batch 8.11 gate (tracks Q6, N6)
- Added: review/2026-12-16-review-batch-31.md, raw/project-decisions/2026-12-16-review-batch-31-notes.md (2 rows FAITHFUL: `std.Queue.Concurrent.seqSpec` proven, `kernel.Resource.guaranteeCase.releaseOnFinError` refuted CE-0146; audit 126/8/25/93; gate PASS on C1–C2)
- Updated: methodology/phase8-search.md (review 31 paragraph; F4 row: `Resource.scala:509` is correct at v3.7.1, the track N6 correction was wrong; gotcha on citations at the pinned tag), methodology/phase8-proofs.md (review 31 on track Q6), methodology/agent-workflow.md (batch 31 entry), index.md

## [2026-12-16] ingest | Phase 8 batch 8.11 gate (review batch 31) and batch 8.12 start
- Added: raw/project-decisions/2026-12-16-phase8-batch12-start.md (decisions 95–96: gate PASS on C1–C2; review 31 notes N1–N5 handled; batch 8.12 = tracks Q7, N7)
- Updated: methodology/project-plan.md (Phase 8 status), index.md; bugs/CE-0145.yaml and bugs/CE-0146.yaml (line citations, review 31 N1–N2); RegistryHeavy.lean (Q6 note status sentence, N3)

## [2026-12-16] ingest | Phase 8 batch 8.12, track N7 (IO finalizers, user callbacks, Dispatcher)
- Added: raw/project-decisions/2026-12-16-phase8-track-n7-notes.md (probe table on v3.7.1, decisions, duplicate searches)
- Updated: methodology/phase8-search.md (track N7 section: CE-0147; finalizer throw/raise, async/cont/fromFuture, timeout candidates not filed; two gotchas), cats-effect/dispatcher-model.md (CE-0147 section, fixed twin 33, correction of the P7D "known" note), index.md

## [2026-12-16] ingest | Phase 8 batch 8.12 track Q7: `std.Queue.Async.seqSpec` proven
- Added: raw/project-decisions/2026-12-16-phase8-track-q7-notes.md (result, smoke run, modules, Lean findings)
- Updated: methodology/phase8-proofs.md (track Q7 section, Limits, See Also), lean/kernel-evaluation.md (Async queue chains section), cats-effect/queue-families-model.md (Async.seqSpec status), index.md

## [2026-12-16] ingest | Review batch 32: Phase 8 batch 8.12 gate (tracks N7, Q7)
- Added: review/2026-12-16-review-batch-32.md, raw/project-decisions/2026-12-16-review-batch-32-notes.md (2 rows FAITHFUL: `std.Dispatcher.canceledFutureFails` refuted CE-0147, `std.Queue.Async.seqSpec` proven; audit 127/9/26/92; gate PASS on C1–C2)
- Updated: methodology/phase8-search.md (review 32 paragraph on N7; gotcha on "known" upstream issues), methodology/phase8-proofs.md (review 32 on track Q7), methodology/agent-workflow.md (batch 32 entry), cats-effect/dispatcher-model.md (review 32 on CE-0147), index.md

## [2026-12-16] ingest | Phase 8 batch 8.12 gate (review batch 32) and batch 8.13 start
- Added: raw/project-decisions/2026-12-16-phase8-batch13-start.md (decisions 97–98: gate PASS on C1–C2; CI failure on 8d93d3d is the T1 race; review 32 N1 and N5 handled; batch 8.13 = tracks Q8, N8)
- Updated: methodology/project-plan.md (Phase 8 status), index.md; bugs/CE-0147.yaml (issue #2448 wording, review 32 N1)

## [2026-12-16] ingest | Phase 8 batch 8.13 track Q8: `std.Queue.twinSeq` false in the model, progress for every queue kind
- Added: raw/project-decisions/2026-12-16-phase8-track-q8-notes.md (result, progress lemma, real-library check, missing out lemma, Lean findings); spikes/queue-twin-seq/README.md
- Updated: methodology/phase8-proofs.md (track Q8 section, Limits, Raw), lean/kernel-evaluation.md (ranked progress section), cats-effect/queue-families-model.md (twinSeq status), index.md

## [2026-12-16] ingest | Track K2: sharded paranoid heavy workflow (decision 86)
- Added: raw/project-decisions/2026-12-15-track-k2-sharded-paranoid-heavy.md (runs 49538334680, 49555466426, 49651455308; local nanoda, con-ron, leanchecker-paranoid measurements)
- Updated: methodology/registry-and-audit.md (sharded workflow, coverage check, realized-constant gotcha), lean/proof-hygiene-and-agent-tooling.md (external kernel limits, nanoda one thread, `--progress`, export-prefix bisection), methodology/project-plan.md (K2 result, Q7)

## [2026-12-16] review | Track K2 workflow change (sharded paranoid heavy), independent check
- Added: review/2026-12-16-review-k2-workflow.md (branch `track-k2` at 2cba0a4 vs origin/main 98d354c; verdict PASS: no check, kernel, axiom allowlist, timeout or coverage requirement weakened; notes N1–N4)
- Updated: lean/proof-hygiene-and-agent-tooling.md (link to the review), index.md

## [2026-12-16] ingest | Phase 8 batch 8.13 track N8: review 32 N2-N4, CE-0148, futureHoldsResult
- Added: raw/project-decisions/2026-12-16-phase8-track-n8-notes.md (N3 companion row and runs; N2 reproducer (D); N4 throw-vs-raise probe and decision; eighth search round on Dequeue/PQueue: probes Q, Q2, Z; CE-0148; duplicate searches; smoke)
- Updated: methodology/phase8-search.md (batch 8.13 track N8 section, two gotchas), cats-effect/dispatcher-model.md (futureHoldsResult, variants 34/35, reproducer (D)), cats-effect/dequeue-pqueue-model.md (CE-0148 section), cats-effect/bracket-model.md (throw-vs-raise candidate), cats-effect/queue-families-model.md (See Also), index.md; bugs/CE-0147.yaml (scenario (D), Unstarted wording, companion row), bugs/CE-0148.yaml (new)

## [2026-12-16] review | Review batch 33: Phase 8 batch 8.13 gate (tracks Q8, N8)
- Added: review/2026-12-16-review-batch-33.md, raw/project-decisions/2026-12-16-review-batch-33-notes.md (3 rows FAITHFUL: `std.Queue.twinSeq` open (false in the model, `open` correct), `std.Dispatcher.futureHoldsResult` open, `std.Dequeue.zeroCapacityFifo` refuted CE-0148; audit 129/9/27/93; review 32 C1 met; gate PASS on C1–C2; notes N1–N7)
- Updated: methodology/phase8-proofs.md (review 33 on track Q8), methodology/phase8-search.md (review 33 on track N8), methodology/agent-workflow.md (batch 33 entry), cats-effect/dispatcher-model.md, cats-effect/dequeue-pqueue-model.md, cats-effect/queue-families-model.md (review 33 notes), index.md (review 33 summaries; lint: removed a stale duplicate row of agent-workflow.md dated 2026-12-15)

## [2026-12-16] ingest | Phase 8 batch 8.13 gate (review batch 33) and batch 8.14 start
- Added: raw/project-decisions/2026-12-16-phase8-batch14-start.md (decisions 99–100: gate PASS on C1–C2; review 33 N2 and N4 handled; batch 8.14 = tracks Q9, N9)
- Updated: methodology/project-plan.md (Phase 8 status), index.md; CatsEffectInLean/Registry.lean (notes of std.Queue.twinSeq and std.Dispatcher.futureHoldsResult, review 33 N2 and N4)

## [2026-12-16] ingest | Phase 8 batch 8.14 track Q9: std.Queue.twinSeq.ordinary proven
- Added: raw/project-decisions/2026-12-16-phase8-track-q9-notes.md (statement for at most `intMax` adds, exact bound from `Queue.scala:101-106`, `:405`, `:422`; strict trace reading `evs` in the Q6/Q7 core; proof; real-library check 41355 pairs on v3.7.1 and series/3.x; 200 ms timeout gotcha)
- Updated: methodology/phase8-proofs.md (track Q9 section), cats-effect/queue-families-model.md (new row), lean/kernel-evaluation.md (strict trace reading section), index.md; CatsEffectInLean/Registry.lean (twinSeq note), CatsEffectInLean/RegistryHeavy.lean (new row), inventory/inventory.csv (22 rows name the new entry)

## [2026-12-16] ingest | Phase 8 batch 8.14, track N9 (review 33 N3, ninth search round)
- Added: raw/project-decisions/2026-12-16-phase8-track-n9-notes.md (CE-0148 k table for k = 2..5 on v3.7.1 and series/3.x; probes H1-H3, M1-M4; model schedule search; duplicate searches); bugs/CE-0149.yaml (`Hotswap#swap` returns another fiber's resource or raises `NoSuchElementException`, regression in 3.7.0, low)
- Updated: methodology/phase8-search.md (batch 8.14 track N9 section and round table), cats-effect/hotswap-model.md (CE-0149), cats-effect/dequeue-pqueue-model.md (review 33 N3: k = 4, k = 3 breaks, fixed twin variant 71), cats-effect/semaphore-mutex-model.md (Mutex twin probes), index.md; bugs/CE-0148.yaml (outputs, `ordinary_inputs`, `fixed_twin`)

## [2026-12-16] review | Review batch 34: Phase 8 batch 8.14 gate (tracks Q9, N9)
- Added: review/2026-12-16-review-batch-34.md, raw/project-decisions/2026-12-16-review-batch-34-notes.md (2 new rows FAITHFUL: `std.Queue.twinSeq.ordinary` proven, `std.Hotswap.swapReturnsOwn` refuted CE-0149; seqSpec rows and `std.Dequeue.zeroCapacityFifo` stay FAITHFUL; audit 131/10/28/93; review 33 C1–C2 not met yet; gate PASS on C1–C2; notes N1–N7)
- Updated: methodology/agent-workflow.md (batch 34 entry), methodology/phase8-proofs.md (review 34 on track Q9), methodology/phase8-search.md (review 34 on track N9), cats-effect/hotswap-model.md (N2–N4), cats-effect/dequeue-pqueue-model.md (variant 71 check), cats-effect/queue-families-model.md (N1), index.md (review 34 summaries)

## [2026-12-16] ingest | Phase 8 batch 8.14 gate (review batch 34) and batch 8.15 start
- Added: raw/project-decisions/2026-12-16-phase8-batch15-start.md (decisions 101–102: gate PASS on C1–C2; review 34 N2 handled; batch 8.15 = tracks Q10, N10)
- Updated: methodology/project-plan.md (Phase 8 status), index.md; bugs/CE-0149.yaml (possible_fix, review 34 N2)

## [2026-12-16] ingest | Phase 8 batch 8.15, track N10 (review 34 N3, N5; tenth search round)
- Added: raw/project-decisions/2026-12-16-phase8-track-n10-notes.md (CE-0149 fixed twin runs and schedule search, N5 decision, CE-0160, round-10 probe table, duplicate searches)
- Updated: methodology/phase8-search.md (batch 8.15 track N10 section, two gotchas), cats-effect/bracket-model.md (CE-0160 section), cats-effect/hotswap-model.md (fixed twin variant 51), index.md; bugs/CE-0149.yaml (fixed_twin), bugs/CE-0160.yaml (new)

## [2026-12-16] ingest | Phase 8 batch 8.15 track Q10: std.Queue.twinSeq.finite proven; ranking
- Added: raw/project-decisions/2026-12-16-phase8-track-q10-notes.md (review 34 N1: new heavy row `std.Queue.twinSeq.finite`, proven; real library 55212 pairs on v3.7.1 and series/3.x; ranking of the open rows for the Q6–Q9 tools, none in reach of one track); spikes/queue-twin-seq/QueueTwinSeqFiniteCheck.scala
- Updated: methodology/phase8-proofs.md (track Q10 section), cats-effect/queue-families-model.md (row table), lean/kernel-evaluation.md (rebuild time), index.md; spikes/queue-twin-seq/README.md

## [2026-12-16] review | Review batch 35: Phase 8 batch 8.15 gate (tracks Q10, N10)
- Added: review/2026-12-16-review-batch-35.md, raw/project-decisions/2026-12-16-review-batch-35-notes.md (2 new rows FAITHFUL: `std.Queue.twinSeq.finite` proven, `core.IO.guaranteeCase.finalizerErrorKeepsPrimary` refuted CE-0160; `std.Hotswap.swapReturnsOwn` stays FAITHFUL with fixed twin variant 51; audit 133/11/29/93; review 34 C1–C2 not met yet; gate PASS on C1–C2; notes N1–N7)
- Updated: methodology/agent-workflow.md (batch 35 entry), methodology/phase8-proofs.md (review 35 on track Q10), methodology/phase8-search.md (review 35 on track N10), cats-effect/bracket-model.md (N1, N2), cats-effect/hotswap-model.md (variant 51 check), cats-effect/queue-families-model.md (row table), index.md (review 35 summaries)

## [2026-12-16] ingest | Phase 8 batch 8.15 gate (review batch 35) and batch 8.16 start
- Added: raw/project-decisions/2026-12-16-phase8-batch16-start.md (decisions 103–104: gate PASS on C1–C2; review 35 N1 handled; batch 8.16 = tracks Q11, N11)
- Updated: methodology/project-plan.md (Phase 8 status), index.md; bugs/CE-0160.yaml (IO#bracket Scaladoc quoted, review 35 N1)

## [2026-12-16] ingest | Phase 8 batch 8.16, track N11: review 35 N2, eleventh search round
- Added: raw/project-decisions/2026-12-16-phase8-track-n11-notes.md (N2 change and outcome sets, probe table S1–S3, T1, T3, P1, L1, A1, duplicate searches)
- Updated: methodology/phase8-search.md (track N11 section, two gotchas), cats-effect/bracket-model.md (CE-0160 `bracketCase` part, Resource path), cats-effect/iolocal-model.md (`asLocal` path of CE-0144), index.md; bugs/CE-0160.yaml (lean `bracketCase`, Resource functions, reproducer cases E, F), bugs/CE-0144.yaml (`asLocal` functions)

## [2026-12-16] ingest | Phase 8 batch 8.16 track Q11: coupling core generic in the harness
- Added: raw/project-decisions/2026-12-16-phase8-track-q11-notes.md (OneChildHarness `HN`/`Harness`, Queue instance `qHI`, Dequeue instance `dHI` with `dequeueProfile`, root starts; theorem types unchanged; plan of tracks Q12–Q15)
- Updated: methodology/phase8-proofs.md (track Q11 section), cats-effect/dequeue-pqueue-model.md (Phase 8 proof work), index.md

## [2026-12-16] review | Review batch 36: Phase 8 batch 8.16 gate (tracks Q11, N11)
- Added: review/2026-12-16-review-batch-36.md, raw/project-decisions/2026-12-16-review-batch-36-notes.md (`core.IO.guaranteeCase.finalizerErrorKeepsPrimary` FAITHFUL as a conjunction, refuted, review 35 N2 closed; 5 Queue rows stay FAITHFUL after the Q11 refactor, theorem types unchanged, no assumed `Harness` field; audit 133/11/29/93; CI heavy audit ran out of time on `dfeefc7`; gate PASS on C1–C2, C1 blocks the batch 8.17 gate; notes N1–N8)
- Updated: methodology/agent-workflow.md (batch 36 entry), methodology/phase8-proofs.md (review 36 on track Q11), methodology/phase8-search.md (review 36 on track N11, T1 correction, gotcha), cats-effect/bracket-model.md (`Resource.make` eager release correction), cats-effect/iolocal-model.md (`asLocal` since 3.6.0), index.md

## [2026-12-16] ingest | Phase 8 batch 8.16 gate (review batch 36) and batch 8.17 start
- Added: raw/project-decisions/2026-12-16-phase8-batch17-start.md (decisions 105–106: gate PASS on C1–C2; heavy audit timeout on dfeefc7 and track T2; batch 8.17 = tracks Q12, N12; merge order Q12 after T2)
- Updated: methodology/project-plan.md (Phase 8 status), index.md

## [2026-12-16] ingest | Phase 8 batch 8.17 track N12: review 36 N1, N4, N6 and twelfth search round
- Added: raw/project-decisions/2026-12-16-phase8-track-n12-notes.md (N1 probe table T4a/T4b/T1a/T2a/T2c; N4 audit coverage; N6 tags; round table R, E, S, V, Mu, M1; duplicate searches), spikes/n12-probe/ProbeN1.scala, ProbeR.scala, ProbeE.scala
- Updated: methodology/phase8-search.md (batch 8.17 track N12 section, gotcha), cats-effect/bracket-model.md (T1 correction done, N12 line), cats-effect/resource-model.md (gotchas: `make` releases at acquire, default `racePair` report = #4697), cats-effect/semaphore-mutex-model.md (3.6.3 twin), cats-effect/memoize-model.md (cancel window candidate), cats-effect/iolocal-model.md (record fixed), methodology/registry-and-audit.md (gotcha: axioms through the registered term), index.md
- Changed outside the wiki: bugs/CE-0160.yaml (`functions`, output), reproducers/CE-0160/Repro.scala (cases E, F with `makeCase`), bugs/CE-0144.yaml (`asLocal` since 3.6.0), Proofs/Phase8/FinalizerThrowRaise.lean (`finalizerErrorKeepsPrimary_refuted` uses both parts). No new bug record.
