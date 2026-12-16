# Differential testing of the Lean model against Cats Effect

> Sources: synthesized from wiki articles on python-formalization, julia-in-lean, formalization precedents, CE source layout, Lean tooling (2026-11-10); TestControl spike (2026-11-10); generator and driver build (2026-11-10); first Lean-vs-Scala replay runs (2026-11-10); generator coverage work (2026-11-10); `RacePair`/`Sleep` runs (2026-11-10); format v1 runs (`syncStep`, `Resource`, `Queue`, `timeout`; 2026-11-10); difftest depth, `timeoutTo` mirror and `runtime` thresholds (track D, 2026-11-10)
> Raw: [Track D notes 2: CE-0121, run limits](../../raw/cats-effect/2026-12-14-track-d-ce0121-notes.md); [Track D notes](../../raw/cats-effect/2026-12-14-track-d-dequeue-pqueue-notes.md); [Track L notes](../../raw/cats-effect/2026-11-15-track-l-latch-barrier-notes.md); [Difftest depth notes (track D)](../../raw/project-decisions/2026-11-10-difftest-depth-track-d-notes.md); [Difftest v1 notes](../../raw/project-decisions/2026-11-10-difftest-v1-notes.md); [RacePair and Sleep notes](../../raw/cats-effect/2026-11-10-racepair-sleep-notes.md); [First difftest agreement notes](../../raw/project-decisions/2026-11-10-first-difftest-agreement-notes.md); [Generator coverage notes](../../raw/project-decisions/2026-11-10-generator-coverage-notes.md); [Generator and driver notes](../../raw/project-decisions/2026-11-10-difftest-generator-driver-notes.md); [Lean decoder notes](../../raw/project-decisions/2026-11-10-lean-difftest-decoder-notes.md); [python-formalization difftest harness](../../raw/python-formalization/2026-10-29-lean-core-and-difftest-harness.md); [Harness code copy](../../raw/lean-tooling/python-formalization-difftest-harness-code.md); [Cedar DRT + Lean FFI](../../raw/lean-tooling/cedar-spec-drt-and-lean-ffi-readmes.md); [TestControl docs](../../raw/lean-tooling/cats-effect-testcontrol-docs.md); [TestControl spike notes](../../raw/cats-effect/2026-11-10-testcontrol-spike-notes.md); [Netsem](../../raw/formalization-precedents/2018-10-netsem-engineering-with-logic-tcp-test-oracle.md); [SibylFS](../../raw/formalization-precedents/2015-10-sibylfs-formal-spec-oracle-based-testing-posix.md); [Orchestrator merge notes](../../raw/project-decisions/2026-11-10-orchestrator-merge-notes.md); [idpoll notes](../../raw/project-decisions/2026-11-10-idpoll-fix-notes.md)

## Overview

Both agent precedents and Cedar require the model to agree with the real implementation on many generated inputs **before** any property is stated. A mismatch is a model bug until proven otherwise. CE adds a new difficulty that the precedents did not have: scheduling nondeterminism. This article records the design. Built so far: the schedule spike, the Scala runner v0 in `difftest/`, the Lean decoder and translation in `tools/Difftest/` (see [Difftest program format v0](difftest-program-format.md)), and the generator, driver and shrinker in `difftest/py/` (sections below). `cediff` runs replay cases on the model; section "Lean vs Scala results". All parts run in CI.

## Rules from precedents

- 100% agreement on ≥50,000 edge-heavy cases over several seeds before stating properties (python-formalization).
- Model is wrong on mismatch: fix the model, never the reproducer, never delete a generator case (julia, python).
- Generators must be type-directed and cover failure paths (Cedar). Measure *semantic* (rule) coverage, not line coverage (KJS, Cedar).
- Shrink failing cases; commit them as a CI regression suite (Cedar, Csmith).
- Run every *proved* statement against the real system too: proofs about wrong models happen (python-formalization found 4).

## Harness shape (proposed)

- Lean side: `lean_exe cediff` reads one JSON case per line (files or stdin) and writes one JSON result per line (python-formalization `pydiff` pattern). Built: decode, translation into `Model.IO`, and the replay run on `Model.Sched`. A subprocess is fast enough: 2,000 cases in 0.14 s.
- Ops that the model cannot run yet (none in format v0 since `RacePair` and `Sleep` are mirrored) and testcontrol mode are reported as `unsupported`. They are not approximated, because an approximation would make agreement meaningless ([Difftest program format v0](difftest-program-format.md), "Lean side").
- Scala side: an sbt project pinned to CE v3.7.1 generates programs (an IO AST), interprets them into real `IO`, runs them, and compares.
- Deterministic runs: a scripted `ExecutionContext` that follows a choice list ([TestControl and schedule replay](../cats-effect/testcontrol.md)); also `TestControl` (single thread, virtual time, random ready-fiber choice with a seed; `tick`, `tickOne`, `tickAll`, `advance`, `results`, `isDeadlocked`). Docs warn it can hide real multi-thread races.

## Handling nondeterminism

- **Refinement, not equality**: each observed CE outcome/trace must be in the set the Lean model allows over all schedules (Netsem/SibylFS "loose spec").
- Better: make the real side **log its choices** (which fiber ran, when cancel was observed) and feed them to the model, so checking is a total function (Netsem lesson).
- **Decision (2026-11-10, spike 0.2): both modes, replay first.** `TestControl` runs only seeds; it cannot take or report a schedule. A small scripted `ExecutionContext` in the public `IORuntime(...)` can do both, on the same IOFiber code path as `TestControl`. Primary mode: replay a choice list on both sides and compare exactly. Secondary mode: refinement for `TestControl` seeds and the real runtime. Choice points are task-level (cede, auto-cede, async resume, fiber end). Details: [TestControl and schedule replay](../cats-effect/testcontrol.md).
- Also run on the real `IORuntime` (work-stealing pool) to catch races TestControl hides; use refinement there.
- Model cancel observation as a nondeterministic choice at each boundary.

## Generator (`difftest/py/gen.py`)

- Seeded and deterministic: case i of seed s depends only on (s, i), the weight table and the size limit. Ids are `g<seed>-<i>`.
- Type-directed: `Gen.prog(T, env, size)` makes a program of type T. `typecheck.py` (first-order unification) checks every case. A `TypeError` in the Scala runner is a generator bug (decision 8). Result on 30,000 cases: 0.
- Weight table `WEIGHTS` (one weight per op and per template) and knobs `CONFIG`. Productions that use a fiber, ref or deferred in scope get ×2.5. Poll gets ×3 inside finalizers.
- Edge-case templates: escaped poll (`uncancelable(p => start(child that uses p))`, also poll inside the child's finalizer), finalizer stacks (1-3 onCancel/guaranteeCase layers around a suspend or cancel point; finalizers raise, suspend, or use an outer poll), cancel child, racePair with the loser in scope, Deferred handoff, Ref updates in parent and child. Async: 0-3 callbacks, sync or later, ok or err, 60% with a finalizer.
- Schedule per case: a choice list (80%), with 1-3 external `{"cancel":h}` choices in 50% of cases (root, a child, or an unknown handle), mostly at steps 1-3. 3% get `maxSteps` 1-5.
- `to_testcontrol(case, seed)` gives the same program in testcontrol mode (no external cancel there).
- Small runtime thresholds (track D): 25 % of cases get a `runtime` field (`CONFIG['p_runtime']`, own RNG, so the rest of the case does not change). Section "Preempt coverage".
- Format v1 (decision 30, [format](difftest-program-format.md) section "Format v1"): 9 % of roots are `syncStep(prog, limit)` (limit 0-10 or `Int.MaxValue`); `timeout`/`timeoutTo` around any program (the source often first sleeps, cedes or never ends, so the timeout fires); queue types in `bind`, queue ops on queues in scope, and `tpl_queue` (consumers `take` or `take.timeout` in started fibers; the parent offers, cancels, joins, drains with `tryTake`: the CE-0003 shape); `allocatedCase` of resource trees (`g_res`), and `tpl_resource` (`make`, then a rest that fails, is canceled or waits, so the release runs). Programs inside resource nodes see no fiber or `Deferred` variables (the Lean resource restriction). A marker `MARK_REL` shows a release that ran.
- Long-lived scenarios (decision 17). An external cancel acts only between tasks, and most old programs ended in their first task. So 60% of root programs are a `tpl_scenario`: the parent starts a child, cedes n times, cancels it (`cancel f`, or an external choice at a hinted step), and often joins it. Child kinds: `masked` (uncancelable region with cedes), `fin` (cancel in the core or inside a `guaranteeCase` finalizer with cedes; sometimes a second canceler fiber), `cb` (waits in an async with a later callback and a finalizer), `nested` (started a grandchild), `escpoll` (escaped poll used in its finalizer), `complete` (parent and child both complete a Deferred). n is in a window such that, under FIFO, the cancel lands at the planned point. 70% of these cases get mostly-FIFO picks. The template is also a normal production (internal cancel only). Mean program size went from 14 to 26 nodes.
- Markers: `delay fn1 arg nat M` (M ≥ 7.7·10^9 encodes kind, region id, enter/exit) around uncancelable bodies and finalizers, in escaped-poll finalizers, and before a join result; `delay fn1 arg f` before `cancel f`. They only add `call` events. They let `coverage.py` see what ran.

## Coverage (`difftest/py/coverage.py`)

- Counts run events of the Scala replay run (not program content). It reruns each case with `maxSteps = 1 .. steps-1`; the prefix traces give the step and the owner fiber of each trace event (0 prefix violations in 161,341 runs).
- Key events (3 seeds × 10,000 cases, before → after): external cancel of a live child 1.2 → 20.9%; async finalizer runs 0.9 → 6.5%; `complete` false 0.3 → 6.5%; finalizer with canceled outcome 6.7 → 15.8%; choice among > 1 ready 16.3 → 56.7%; cancel while masked then region exit → 6.2%; cancel during a finalizer → 6.6%; escaped poll used in a finalizer → 6.6%; callback after the owner was canceled 1.4 → 8.0%; join on a canceled fiber → 18.9%; cancel of a nested parent 0.04 → 5.9%. Blocked + fuel 19.2 → 20.2%. Full table: [raw note](../../raw/project-decisions/2026-11-10-generator-coverage-notes.md).
- `selftest.py` asserts each key event in ≥ 3.5% of 600 cases and blocked + fuel < 25%.
- Seen in Scala runs: the known "masked end" behaviour (a fiber canceled while masked, whose masked region is its last action, completes `Succeeded`; [Scheduler model](../cats-effect/scheduler-model.md)) is now frequent. Docs and laws for it are not checked yet.

## Driver (`difftest/py/drive.py`)

- `run`: generate, run Scala (`difftest/run.sh`, replay and testcontrol), run Lean (`--lean "lake exe cediff"`), sort into bins, `--shrink` mismatches into the corpus.
- `check FILE…`: fixed case files on Scala and Lean; fails unless each case agrees or is `unsupported`.
- `scala-check`: Scala alone. Replay and testcontrol determinism, "TestControl outcome is a replay outcome" over FIFO + 8 random schedules, coverage histogram (static ops and patterns, trace events, schedule events), timing.
- Compare. Replay: Lean lists the fields it can compare (`compare`); now all nine Scala fields (outcome, trace, steps, time, schedule, fifoFrom, fibers, pending, failures). They must be equal; the first differing field is the detail. Testcontrol: refinement. Proposed Lean output: `"outcomes":[{"outcome","trace"}…]` and `"complete":bool`; not in the set and complete → mismatch; not complete → inconclusive. Scala `inconclusive` (step cap) → inconclusive.
- Automatic bins: `agree`, `unsupported` (Lean prints `"outcome":"unsupported"`; not a mismatch), `inconclusive`, `mismatch`, `known-model-bug` (a mismatch of a case that matches a predicate in `drive.py` `KNOWN_MODEL_BUGS`), `harness`, `generator-bug`, `hang` (a timed-out batch is bisected to the case). `run` fails on `known-model-bug` too, unless `--allow-known-model-bugs` is given (CI gives it: seed 3 of its 3 × 2,000 cases has one `idpoll` case; the corpus pins each known bug). `run` prints the bins per seed.
- Shrinker: greedy delta debugging over well-typed candidates (replace a node by a child or by `raise 0`/`never`/`pure`/`canceled`/`cede`, drop seq elements, callbacks, finalizers, tags; drop choice chunks; picks → 0; with a program candidate, also all cancel handles → 0 and the picks before a cancel folded into one pick 0, because removing a `start` moves the handles). A candidate is kept only if it is strictly smaller and the mismatch field is the same (without "strictly smaller" it cycles). One Scala batch and one Lean batch per round.
- Self-test `difftest/py/selftest.py` (about 30 s since track T1, limit 60 s, CI job `difftest`): type checker, generator determinism, no generator bug, Scala determinism, bins and shrinking with a fake Lean side (`mock_lean.py`, planted fault: one missing `fin onCancel` event; a 113-node case shrinks to 3 nodes), corpus rerun, minimum run-event coverage.

## Corpus (`difftest/corpus/`)

One JSON file per shrunk mismatch: `case`, `scala` (outcome, trace), `lean`, `field`, `expect` (`agree` by default, or `mismatch` for an accepted difference), `triage`, `note`, `found`. `drive.py corpus [--lean CMD]` fails if the Scala result changed or the Lean result is not `expect`. Format table: `difftest/README.md`. Entries: three regression cases of the fixed model bug `idpoll` (`fixed-idpoll-*.json`, `expect: agree`). A `known-model-bug` entry fails the corpus check when the model is fixed, as a reminder to change `expect`.

## Scala-only results (2026-11-10)

3 seeds × 10,000 cases in 50 s. 0 generator bugs, 0 hangs. Replay and testcontrol runs are deterministic (30,000 and 12,000 cases, each run twice). TestControl outcome in the replay outcome set: 99.8% with 9 schedules per case; every outcome miss was found with more schedules (sampling gap, not a runtime difference). Weak coverage then: async finalizer runs 0.9%, external cancel of a child 1.9%. Full histogram: [raw note](../../raw/project-decisions/2026-11-10-difftest-generator-driver-notes.md). Fixed by the scenario template (section Coverage). After it: 0 generator bugs, replay and testcontrol still deterministic; TestControl outcome in the replay outcome set 99.2% (outcome and trace 87.4%: more steps per program, so 9 schedules sample less of the space).

## Lean vs Scala results (2026-11-10)

Replay mode, all nine fields compared. Details: [First difftest agreement notes](../../raw/project-decisions/2026-11-10-first-difftest-agreement-notes.md).

| run | agree | unsupported | mismatch |
|-----|------:|------------:|---------:|
| seeds 1, 2, 3 × 2,000 | 1588, 1663, 1616 | 412, 337, 384 | 0 |
| seeds 1-10 × 10,000 | 81,663 | 18,337 | 0 |
| seeds 11-20 × 10,000, max size 80 | 80,148 | 19,852 | 0 |
| `basic.jsonl` + `sched.jsonl` | 29 | 4 | 0 |
| after `RacePair`/`Sleep`: seeds 1-5 × 10,000 | 10,000 each | 0 | 0 |
| after `RacePair`/`Sleep`: seeds 11-20 × 10,000, max size 80 | 100,000 | 0 | 0 |
| after `RacePair`/`Sleep`: `basic`, `sched`, `deferred`, `racesleep` | 51 | 2 (testcontrol) | 0 |
| format v1: seeds 1-6 × 10,000 | 58,946 | 1,043 (`timeoutTo`) | 0 (+ 11 `known-model-bug`) |
| format v1: all 7 fixed files | 113 | 3 (2 testcontrol, 1 `timeoutTo`) | 0 |

- No model bug found: every runnable case agreed on the first full run, also after `RacePair` and `Sleep` ([RacePair and Sleep notes](../../raw/cats-effect/2026-11-10-racepair-sleep-notes.md)).
- Before `RacePair`/`Sleep`: `sleep` in 13% of cases, `racePair` in 7% were unsupported. Now no replay op is unsupported. Testcontrol cases: all (decision 15).
- Mutation test (one planted bug in `Step.lean`, 8,153 runnable cases): 9 of 13 mutants killed (12 to 250 mismatches each). 3 survivors are equivalent in single-thread replay. 1 was a coverage gap (2+ fibers waiting on one `Deferred` at `complete`); `difftest/cases/deferred.jsonl` now kills it.
- Mutation test of `RacePair`/`Sleep` (seed 1, 10,000 cases): 9 of 11 mutants killed (7 to 263 mismatches). 2 survive generated cases (wake order of timers with one due time); `racesleep.jsonl` (`sleep-order`) kills them.
- Format v1 ([notes](../../raw/project-decisions/2026-11-10-difftest-v1-notes.md)): the first runs of the `syncStep`, `Resource`, `Queue` and `timeout` mirrors found one model bug, `idpoll`: the `Timeout` and `Resource` mirrors (and `Std/Queue.lean`, not visible in runs) turn `poll(fa)` with the `IdPoll` of `syncStep` into `UnmaskRunLoop(fa, 0, 0)`, so the root fiber stays masked. It is not fixed here (the difftest does not edit `CatsEffectInLean/`); 3 shrunk cases are in the corpus. Static coverage per case (seeds 1-6 × 10,000): `syncStep` 9.2 %, `timeout` 12.5 %, `timeoutTo` 1.7 %, `queueNew` 9.0 %, `queueOffer` 5.8 %, `queueTake` 8.3 %, `queueTryTake` 6.1 %, `allocatedCase` 17.3 %, `rPure` 5.6 %, `rEval` 10.5 %, `rMake` 12.1 %, `rFlatMap` 9.3 %. Run events (seed 1 × 3,000): `TimeoutException` seen 2.1 %, a `Resource` release ran 1.5 %. Mutation check of the v1 glue (seed 1 × 10,000): `timeout` with `ms + 1` killed (307 mismatches); `syncStep` with `limit + 1` killed weakly (5 mismatches).
- CI job `difftest` runs `check` on the fixed files (`basic`, `sched`, `deferred`, `racesleep`, `syncstep`, `resource`, `queue`, `preempt`), the corpus, and 3 × 2,000 generated replay cases with `--min-v1-agree 150` (lowest op now 323). Any mismatch fails the job.
- The 50,000-case gate is met for the replay mode, all ops (150,000 cases after `RacePair`/`Sleep`). Format v1 per op (track D, below): each v1 op is in more than 50,000 agreeing cases over 12 seeds. Still open: testcontrol refinement, and refinement against the multi-threaded runtime.

### Format-v1 depth (track D, 2026-11-10)

Phase 5 gate caveat 4. `drive.py run` now prints the agreeing cases per format-v1 op (`--json`: `v1_op_agree`); `--min-v1-agree N` fails the run if an op has fewer. Details: [Difftest depth notes (track D)](../../raw/project-decisions/2026-11-10-difftest-depth-track-d-notes.md).

| op | before: seeds 1-6 × 10,000 | after: seeds 101-112 × 100,000 |
|----|------:|------:|
| syncStep | 5,392 | 108,490 |
| timeout | 7,311 | 153,662 |
| timeoutTo | 0 (unsupported) | 68,647 |
| queueNew | 5,241 | 108,973 |
| queueOffer | 3,348 | 70,928 |
| queueTake | 4,835 | 100,409 |
| queueTryTake | 3,586 | 74,189 |
| allocatedCase | 10,082 | 208,695 |
| rPure | 3,263 | 65,960 |
| rEval | 6,108 | 127,666 |
| rMake | 7,067 | 147,068 |
| rFlatMap | 5,439 | 112,859 |

- After: 1,200,000 of 1,200,000 cases agree (25 % with small `runtime` thresholds). Each op has more than 5,000 agreeing cases in each seed.
- `timeoutTo` with a user fallback is now mirrored (`Timeout.timeoutToIO`); generator weight 0.35 → 1.2 (it was low only because the op was unsupported).
- Two glue bugs, found by the first 1.2 million run (5 mismatches), fixed; corpus entries `fixed-gcfin-snapshot-*`, `fixed-usererr-999998-*`:
  - `gcFinThen` built `run(fin)` of `guaranteeCase` one closure late. `*>` takes its argument by value, so Scala builds it in the closure before. An auto-yield in between showed it (only with small thresholds).
  - `UserError(999998)` had the Lean code of the model `TimeoutException` (`10^6 = 999998 + 2`), so `failures` printed `TimeoutException`. A program can catch a timeout (`nat 999998`) and raise it again.
- Lesson: a comment "nothing else runs in between" was a schedule assumption. Small runtime thresholds test such assumptions cheaply.

## Preempt coverage (track D, 2026-11-10)

Phase 5 gate caveat 3: `preempt` choices of `Model/SchedP.lean` had no difftest.

- An auto-yield (`IOFiber.scala:224-240`) and `SchedP.preemptRun` build the same fiber record (`resumeTag = AutoCedeR`, `resumeIO = _cur0`, enqueue; `Step.lean:1141-1144`). `IORuntimeConfig().copy(cancelationCheckThreshold = c, autoYieldThreshold = a)` is public, so a small `a` puts this transition after every few run-loop iterations, on the real runtime and on the model, in exact replay mode.
- Case field `runtime` ([format](difftest-program-format.md), "Test case and run modes"); fixed cases `difftest/cases/preempt.jsonl` (14 cases: two children, a cancel that lands between two `delay`s, a masked child, `timeoutTo`).
- Covered: preemption at many positions (periods 2-32 iterations), combined with picks and external cancels. About 300,000 agreeing generated cases in the 1.2 million run.
- Not covered: a preemption with a pending cancel from another thread (`Loop.flush`); true parallel runs. Refinement against the multi-threaded runtime needs a compiled bounded `exploreP` with a `complete` flag; estimate 2-3 agent days (raw note).

## Format v2 queue ops (Phase 7, track Q)

Ops `qNew`, `qOffer`, `qTryOffer`, `qTake`, `qTryTake`, `qSize` (and since review batch 20 `qTryTakeN`: 63,000 of 63,000 agree, seeds 11-13) on both queue families ([Queue families model](../cats-effect/queue-families-model.md)). Generator template `tpl_queue2` with its own RNG stream (as `parTraverseN`), so no other op's coverage changes; `selftest.py` passes. Fixed cases `queue2.jsonl`: 222 agree. Generated: seeds 71-73 × 22,000 (`--boost tpl_queue2=11`): 66,000 agree, 52,941 agreeing cases per op, 0 mismatch on the first run.

## Triage bins for a mismatch

model bug · harness/glue bug · deliberate model simplification · intended CE behaviour (spec decision) · underspecified (ask maintainers) · real CE bug. Expect most early mismatches to be model bugs. A human sets the bin in the corpus entry (`triage`: `model-bug`, `harness-bug`, `model-simplification`, `intended-ce-behaviour`, `underspecified`, `ce-bug`; default `untriaged`).

## Status after difftest v1 (2026-11-10)

- Format v1 adds `syncStep`, `Resource` (`make`, `eval`, `flatMap`, `pure`, `allocatedCase`), `Queue.unbounded` (`offer`, `take`, `tryTake`) and `timeout`.
- 6 seeds x 10,000 replay cases: 58,957 agree, 0 mismatch. Unsupported: 1,043 cases, all `timeoutTo` with a user fallback.
- The 3 calibration witnesses (CE-0001 case 4, CE-0002 case C, CE-0003 program A) are fixed cases, and they agree.
- Model bug found and fixed: "idpoll" ([idpoll notes](../../raw/project-decisions/2026-11-10-idpoll-fix-notes.md)). A known model bug must keep CI red until fixed; CI never uses `--allow-known-model-bugs`.

## Gotcha: sbt class path cache

`difftest/run.sh` caches the sbt class path. sbt prints a terminal escape after the class path line, so take the line that ends in `.jar` or `/classes`, never the last line. A stale local cache hid this bug; CI was red for 4 pushes. Test harness changes in a clean clone ([merge notes](../../raw/project-decisions/2026-11-10-orchestrator-merge-notes.md)).

## Format v2, track L (Phase 7, 2026-11-15)

Ops `cdlNew`, `cdlRelease`, `cdlAwait`, `cbNew`, `cbAwait` (`std.CountDownLatch`, `std.CyclicBarrier`). Templates appended with their own RNG (`p_latch`), as for `parTraverseN`; other cases do not change. A mutation check runs each wrong variant of the mirror in the translation: all 7 were killed, but only after a template for the second cancel race (`tpl_barrier_race`). Lesson: a mutant that survives shows a coverage gap of the generator, not a correct model. Details and counts: [CountDownLatch and CyclicBarrier model](../cats-effect/latch-barrier-model.md).

## Format v2, track V (Phase 7, 2026-11-25)

Ops `supUse`, `supervise` (`std.Supervisor`). Template `tpl_sup` with its own RNG (`p_sup`). Lessons: (1) a closure code that embeds other closure references doubles per level; a value that user code holds must not embed a source code (8 GB on a 4-`supervise` case before the fix); (2) a documented library exception needs `LIB_EXNS` in `drive.py`, or the case is binned `generator-bug`; (3) `opcount.py --start` lets several processes share one seed. Counts: [Supervisor model](../cats-effect/supervisor-model.md).

## Format v2, track P7D (Phase 7, 2026-11-25)

Ops `dUse`, `dSubmit`, `dForget`, `dCancel`, `dPoll` (`std.Dispatcher`). Template `tpl_disp` with its own RNG (`p_disp`). Lessons: (1) a nondeterministic library choice (`ThreadLocalRandom` worker) is fixed by setting the library's `Cpus` field in a shim, and kept as a model input; a JVM flag (`-XX:ActiveProcessorCount=1`) also works but changes the JVM for every op (it moved a track V identity-hash order and failed the self-test); (2) never wait on a Scala `Future` with `IO.fromFuture` in the harness (not cancelable: a lost Future hangs the case); poll `Future#value`; (3) the map-order alternatives cost k! replays: keep the map counters of a template small (cost limit; record it); (4) a bug can show first as an *agreeing* generated case (CE-0091: both sides dropped the effect). (5) Identity hashes: HotSpot's default identity hash is a per-thread sequence, so a `ConcurrentHashMap` keyed by objects without `hashCode` (the `Supervisor` state) iterates differently depending on the earlier cases of the JVM batch; `run.sh` and the golden-test JVM now use `-XX:+UnlockExperimentalVMOptions -XX:hashCode=2` (insertion order everywhere; this fixed 11 `CasesSuite` failures on `main` and a self-test prefix violation; decision 67, [note](../../raw/project-decisions/2026-11-25-decision-67-jvm-hashcode.md): not a weaker gate, the Lean outcome set still allows every map order). Counts: [Dispatcher model](../cats-effect/dispatcher-model.md).

## Format v2, track A (Phase 7, 2026-11-30)
Ops `acOf`, `acEmpty`, `acGet`, `acSet`, `acGetAndSet`, `acModify`, `acUpdate`, `acGetAndUpdate`, `acUpdateAndGet`, `acEvalModify`, `acEvalUpdate`, `acEvalGetAndUpdate`, `acEvalUpdateAndGet` (`std.AtomicCell`, both implementations). Template `tpl_ac` with its own RNG (`p_ac`). The first 300 generated cases and the 36 fixed cases agreed on the first run. Lessons: (1) the Lean side was 80 times slower than Scala: nested closure references double the code size and the decode is quadratic (fix: store a handle as `.ref q`, small captured environments; see [AtomicCell model](../cats-effect/atomiccell-model.md)); (2) record op results with `map fn1`, not `bind`: bound values grow every later captured environment. (3) `selftest.py` has two tight budgets (blocked + fuel below 25 %, `origin/main` at 24.8 %; 60 s, mostly the shrink of the largest mock mismatch): a generated deadlock that holds a lock blocks the parent too, and a large appended part slows the shrink; keep generated deadlocks out (fixed cases cover them) and append to small programs only. Counts: [AtomicCell model](../cats-effect/atomiccell-model.md).

## Format v2, track H (Phase 7, 2026-11-30)

Ops `hsUse`, `hsSwap`, `hsGet`, `hsClear` (`std.NonEmptyHotswap`, deprecated `std.Hotswap`). Template `tpl_hs` with its own RNG (`p_hs`). Lessons: (1) the difftest is sensitive to the node count of library code under small auto-yield thresholds: a `raise(...)` that returns `F.raiseError` is an `Error` node, one run-loop iteration more than a throw inside the lambda (7 of 1,500 cases had `steps` one off until the mirror used the node); (2) the program format's `attempt` catches only `UserError`s, so a late op that raises a library exception ends the program; a two-step library failure (CE-0100: a late `get`, then a late `swap`) needs the first step in an unjoined fiber; (3) a bug that ends in a hang shows as an agreeing `blocked` case on both sides. Counts: [Hotswap model](../cats-effect/hotswap-model.md).

## Format v2, track D (Phase 7, 2026-12-14)

Ops `dqNew`, `dq*` (14 `Dequeue` methods, both ends, `reverse`, batch ops) and `pqNew`, `pq*` (7 `PQueue` methods). Templates `tpl_dq`, `tpl_pq` with their own RNGs (`p_dq`, `p_pq` = 0.03). The parent runs only non-blocking ops; fibers with blocking ops are canceled, the others joined; the drain is `tryTake*N(None)`. 180,000 generated cases agree (minimum per op 62,707 over three seeds); 30 fixed cases (`dequeue.jsonl`). Lessons: (1) a background command stops at its time limit (2 h); `opcount.py` prints its per-op table only at the end, so a run that is stopped loses all counts. Keep one run at or below about 22,500 cases (0.15–0.2 s per case with 8 difftest processes on the machine), and run more processes in waves. (2) Refinement does not catch a bug that the model also has: CE-0120 shows as an agreeing fixed case, and CE-0121 (a canceled `tryTakeN` loses elements) is out of reach because the programs never cancel a fiber at a chosen step of a batch take. The random-schedule smoke test of the statements (`lake exe dqsmoke`) found CE-0121. (3) `Json.scala` op lists that other lists use must be `lazy val` (a static-init order NPE otherwise). Counts: [Dequeue and PQueue model](../cats-effect/dequeue-pqueue-model.md).

## Self-test speed, track T1 (Phase 8, 2026-12-15)

The self-test took 60.2 s in CI on `7fce046` (limit 60 s). Profile: most of the time is waiting on about 30 JVM runs (start-up about 0.5 s each; a 400-case run uses about 3 CPUs for its JIT); the shrink of the mock mismatch ran Scala and the mock Lean one after the other in each of its 9 rounds; the static op coverage walked each program once per op. Fixes, with no check, threshold or sample size changed: `drive.run_both` runs the Scala and Lean batches at the same time (shrink, `corpus --lean`); the self-test runs its two Scala determinism runs and the mock run at the same time; op names once per case (`ops_of`); `run.sh` takes `DIFFTEST_JAVA_OPTS`, and the self-test sets C1-only JIT (`-XX:TieredStopAtLevel=1`, a third of the CPU time, byte-identical output). On 4 CPUs: 42–44 s to 27–30 s. Generated cases, op counts, bins and shrunk case have the same hashes. Lesson: in short JVM batches the C2 JIT costs more CPU than it saves; parallel processes help only when they do not compete for the same CPUs. A dynamic CDS archive did not help. Details: [track T1 note](../../raw/project-decisions/2026-12-15-track-t1-selftest-speed.md). Independent gate check (decision 94): PASS; residual risk: the wall-clock hang timeout under load can fail a run loudly, never hide a mismatch ([gate check](../../raw/project-decisions/2026-12-15-track-t1-gate-check.md)). Race found after the merge: on a new checkout, concurrent `run.sh` processes all started sbt to build the class path, and one failed on the sbt boot lock (CI run 49663838712). Fix: `run.sh` builds the class path under an exclusive `flock` and checks again inside the lock ([note](../../raw/project-decisions/2026-12-16-run-sh-classpath-lock.md)).

## See Also

- [Difftest program format v0 and Scala runner](difftest-program-format.md)
- [Agent workflow and review protocol](agent-workflow.md)
- [Lessons for Cats Effect in Lean](lessons-for-cats-effect.md)
- [Modeling approaches](../semantics/modeling-approaches.md)
- [Source layout](../cats-effect/source-layout.md)
- [Dequeue and PQueue model](../cats-effect/dequeue-pqueue-model.md)
- [TestControl and schedule replay](../cats-effect/testcontrol.md)
- [Scheduler model (multi-fiber, replay)](../cats-effect/scheduler-model.md)
- [Formalization precedents](../precedents/formalization-precedents.md)
- [CountDownLatch and CyclicBarrier model](../cats-effect/latch-barrier-model.md)
- [Supervisor model](../cats-effect/supervisor-model.md)
- [AtomicCell model](../cats-effect/atomiccell-model.md)
