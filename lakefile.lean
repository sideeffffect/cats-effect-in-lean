import Lake
open Lake DSL

package "cats-effect-in-lean" where
  version := v!"0.1.0"

@[default_target]
lean_lib «CatsEffectInLean» where
  -- add library configuration options here

-- Registry audit (meta code, not part of the library): `lake exe audit`.
-- See wiki/methodology/registry-and-audit.md.
lean_lib Audit where
  srcDir := "tools"
  roots := #[`Audit.Core]

lean_exe audit where
  srcDir := "tools"
  root := `Audit.Main

-- Fixtures for the audit self-test (scripts/test_audit.sh). Not a default target,
-- so `lake build`, `lake check` and the axiom audit of the library never see them.
lean_lib AuditFixtures where
  srcDir := "test"
  globs := #[.submodules `AuditFixtures]

lean_exe audit_fixture where
  srcDir := "test"
  root := `AuditFixtures.Main

-- Difftest harness, Lean side (test code, not part of the library): decoder of the
-- JSON program format (v1; v0 accepted), translation into `Model.IO`, and `lake exe cediff`.
-- See wiki/methodology/difftest-program-format.md ("Lean side").
lean_lib Difftest where
  srcDir := "tools"
  roots := #[`Difftest.Prog, `Difftest.Closure, `Difftest.Translate, `Difftest.Env, `Difftest.Replay,
    `Difftest.Tests]

lean_exe cediff where
  srcDir := "tools"
  root := `Difftest.Main

-- CE-0002 fixed-twin checks (review rule "fixed twin", decision 39). Supporting evidence, not a
-- registered property. One `decide +kernel` here needs up to 13 GB, so these modules are not in
-- the default target: CI builds them in a separate job, one module per Lean process
-- (`scripts/check_twin_checks.sh`), with its own axiom check.
lean_lib TwinChecks where
  roots := #[`CatsEffectInLean.Proofs.Calibration.ResourceEvalFixed,
    `CatsEffectInLean.Proofs.Calibration.ResourceEvalFixedOld,
    -- CE-0005 fixed-twin check and the track G smoke tests (Phase 6): several minutes each,
    -- so not in the default build (decision 45)
    `CatsEffectInLean.Proofs.Phase6.BracketFullFixed,
    `CatsEffectInLean.Proofs.Phase6.BracketSmoke,
    -- CE-0030 fixed-twin check (track M, Phase 6)
    `CatsEffectInLean.Proofs.Phase6.MemoizeFixed,
    -- CE-0020 fixed-twin check (track Res, Phase 6; review batch 5)
    `CatsEffectInLean.Proofs.Phase6.ResourceBothFixed,
    -- CE-0060 fixed-twin check (Phase 7, track S)
    `CatsEffectInLean.Proofs.Phase7.SemaphoreCountFixed,
    -- Supervisor variant 11 (restart path) wrong-function check (track V; review batch 16, N3)
    `CatsEffectInLean.Proofs.Phase7.SupervisorRestartWitness,
    -- CE-0120 fixed-twin check (Phase 7, track D)
    `CatsEffectInLean.Proofs.Phase7.DequeueFrontNFixed,
    -- CE-0121 fixed-twin check (Phase 7, track D; review batch 20, C2)
    `CatsEffectInLean.Proofs.Phase7.DequeueTakeNFixed,
    -- CE-0140 fixed twin (Phase 8, track E): spec mask model on a schedule family
    `CatsEffectInLean.Proofs.Phase8.PollInFinalizerFixed,
    -- CE-0141 fixed twin (Phase 8 batch 8.2, track G; review batch 21, C3): fixed scheduler step
    `CatsEffectInLean.Proofs.Phase8.RacePairReportFixed]

-- Leak smoke test of track R (Phase 6): exact bounded search (`exploreP`) of `race`, `both`,
-- `raceOutcome`, `bothOutcome` and `timeout` over a small family of sides, with the leak
-- observation of `Model/Leak.lean`. `lake exe leaksmoke`. Test code, not part of the library.
lean_exe leaksmoke where
  srcDir := "tools"
  root := `LeakSmoke.Main

-- Heavy proofs (decision 55): proofs that take more than about 5 minutes. Not a default target,
-- so the main CI job (`lake build`, `lake check`, 60 min) does not build them. Their registry is
-- `CatsEffectInLean/RegistryHeavy.lean`. CI job `heavy-proofs` builds the modules one Lean
-- process at a time and audits both registries (`scripts/check_heavy_proofs.sh`,
-- `lake exe audit_heavy`). The roots must match `CatsEffectInLean.heavyModules`.
lean_lib HeavyProofs where
  roots := #[`CatsEffectInLean.Proofs.Phase6.RaceLaw,
    -- Phase 7, track P7D: Dispatcher witnesses, battery, refutations (kernel runs in chunks)
    `CatsEffectInLean.Proofs.Phase7.DispatcherBattery,
    -- decision 69 (CI time of the main job): kernel-heavy witness, battery and example modules
    -- (no registry `thm`, imported by no default module), checked in the heavy matrix: sandboxed
    -- build, axioms of every constant (tools/ModuleAxioms.lean), leanchecker replay
    `CatsEffectInLean.Proofs.Phase7.SupervisorWitness,
    `CatsEffectInLean.Proofs.Phase7.QueueBatteryConcOther,
    `CatsEffectInLean.Proofs.Phase7.QueueWrongFunction,
    `CatsEffectInLean.Proofs.Phase7.QueueBatteryAsyncOther,
    `CatsEffectInLean.Proofs.Phase7.SemaphoreWitness,
    `CatsEffectInLean.Proofs.Phase7.SemaphoreBattery,
    `CatsEffectInLean.Proofs.Calibration.SyncStepTwin,
    `CatsEffectInLean.Proofs.Phase7.QueueBatteryConc,
    `CatsEffectInLean.Proofs.Phase7.LatchWitness,
    `CatsEffectInLean.Proofs.Phase7.QueueBatteryAsync,
    `CatsEffectInLean.Proofs.Phase7.LatchBattery,
    `CatsEffectInLean.Proofs.Phase6.ParTraverseWitness,
    `CatsEffectInLean.Model.EnumPExamples,
    `CatsEffectInLean.Proofs.Phase7.QueueBatterySync,
    `CatsEffectInLean.Proofs.Phase7.QueueWitness,
    `CatsEffectInLean.Proofs.Phase7.QueueBatteryHonest,
    `CatsEffectInLean.Model.ResourceUseExamples,
    `CatsEffectInLean.Proofs.Phase7.QueueBatteryFactory,
    -- Phase 7, track A: AtomicCell decision 63 battery and witnesses (kernel runs of 1.2 to 3.6
    -- min, up to 6.1 GB each; decision 69: heavy matrix, not the default target)
    `CatsEffectInLean.Proofs.Phase7.AtomicCellBatteryA,
    `CatsEffectInLean.Proofs.Phase7.AtomicCellBatteryB,
    `CatsEffectInLean.Proofs.Phase7.AtomicCellBatteryC,
    `CatsEffectInLean.Proofs.Phase7.AtomicCellWitness,
    `CatsEffectInLean.Proofs.Phase7.AtomicCellWitnessConc,
    -- review batch 19, C2: one-sided wrong function of acTwin (closed-state certificate, 559 states)
    `CatsEffectInLean.Proofs.Phase7.AtomicCellTwin,
    -- Phase 7, track H: Hotswap refutation (CE-0100), witnesses, battery (kernel runs HotswapRuns/R_*, in chunks)
    `CatsEffectInLean.Proofs.Phase7.HotswapBattery,
    -- Phase 7, track D: Dequeue/PQueue decision 63 battery and witnesses (kernel runs of about
    -- 17 s and 3 GB each; decision 69)
    `CatsEffectInLean.Proofs.Phase7.DequeueBatteryA,
    `CatsEffectInLean.Proofs.Phase7.DequeueBatteryB,
    `CatsEffectInLean.Proofs.Phase7.DequeueBatteryC,
    `CatsEffectInLean.Proofs.Phase7.DequeueWitness,
    -- review batch 20, C3: one-sided wrong function of dqQueueTwin (closed-state certificate,
    -- 1,085 states; 76 s, 3.6 GB)
    `CatsEffectInLean.Proofs.Phase7.DequeueTwin,
    -- Phase 7, batch 7.4, track M: MapRef decision 63 battery and witnesses (kernel runs; decision 69)
    `CatsEffectInLean.Proofs.Phase7.MapRefBatteryA,
    `CatsEffectInLean.Proofs.Phase7.MapRefBatteryB,
    `CatsEffectInLean.Proofs.Phase7.MapRefWitness,
    -- Phase 8, track E: CE-0141 refutation (exact racePair outcome set: 158 s, 13.7 GB; decision 69)
    `CatsEffectInLean.Proofs.Phase8.RacePairReport,
    -- Phase 8, batch 8.3, track P2: std.Semaphore.seqSpec proof (14 sym_run segments: 4:40 min,
    -- 2.5 GB; decision 69)
    `CatsEffectInLean.Proofs.Phase8.SemSeqSpec,
    -- Phase 8, batch 8.4, track P3: std.AtomicCell.seqSpec proof (23 sym_run_ac segments per
    -- implementation, one module each, and the main theorem; decision 69)
    `CatsEffectInLean.Proofs.Phase8.ACSeqK0,
    `CatsEffectInLean.Proofs.Phase8.ACSeqK1,
    `CatsEffectInLean.Proofs.Phase8.ACSeqSpec,
    -- track K (review batch 23 C4): proofs that use the tactic modules SymRun and SyncHandoffTactic
    -- (`import Lean`). In the default target the Lean library (164,016 declarations) entered the
    -- `lake check --paranoid` export and nanoda needed more than 20 GB (runs 49373652540,
    -- 49405964684). Heavy modules: export roots are their constants and the dependency closure.
    `CatsEffectInLean.Proofs.Phase8.MutexSeqSpec,
    `CatsEffectInLean.Proofs.Phase8.SyncHandoff,
    -- batch 8.5, track P4: schedule lemma for any number of fibers; imports SingleFiber (heavy
    -- since track K), so heavy too (no registry `thm` yet)
    `CatsEffectInLean.Proofs.Phase8.MultiFiber,
    -- batch 8.6, track Q: chains of MStep, the msym_run / msym_eq tactics (import Lean) and the
    -- root side of the Queue harness join protocol (no registry `thm` yet)
    `CatsEffectInLean.Proofs.Phase8.MChain,
    `CatsEffectInLean.Proofs.Phase8.MSymRun,
    `CatsEffectInLean.Proofs.Phase8.JoinRoot,
    -- batch 8.7, track Q2: child-side queue script segments with a free capacity (msym_run_q,
    -- import Lean; no registry `thm` yet)
    `CatsEffectInLean.Proofs.Phase8.QueueChild,
    -- batch 8.8, track Q3: child start/end/cede, root join positions and done-during-join
    -- paths, drain loop, Synchronous segments (import Lean; no registry `thm` yet)
    `CatsEffectInLean.Proofs.Phase8.QueueSegs,
    -- batch 8.9, track Q4: family chains (frames that the other fiber changes), the fsym_run
    -- tactic (import Lean), child ops as family chains (no registry `thm` yet)
    `CatsEffectInLean.Proofs.Phase8.FamChain,
    `CatsEffectInLean.Proofs.Phase8.FamSymRun,
    `CatsEffectInLean.Proofs.Phase8.QueueFam,
    -- batch 8.10, track Q5: the remaining segments as family chains (import Lean)
    `CatsEffectInLean.Proofs.Phase8.QueueFam2,
    `CatsEffectInLean.Proofs.Phase8.FamFrame,
    -- batch 8.11, track Q6: root chains with TrA0/TrD, the coupling core (import Lean)
    `CatsEffectInLean.Proofs.Phase8.QueueFam3,
    `CatsEffectInLean.Proofs.Phase8.QueueConcCore,
    `CatsEffectInLean.Proofs.Phase8.QueueConcChild,
    `CatsEffectInLean.Proofs.Phase8.QueueConcSpec,
    -- batch 8.12, track N7: CE-0147 refutation (Dispatcher runs R29, R30, R31, R35; kernel in chunks)
    `CatsEffectInLean.Proofs.Phase8.DispatcherFuture,
    -- batch 8.13, track N8: std.Dispatcher.futureHoldsResult witnesses and wrong functions 34, 35
    -- (value-harness runs DispatcherValueRuns/R01-R04; kernel in chunks)
    `CatsEffectInLean.Proofs.Phase8.DispatcherValue,
    -- batch 8.13, track N8: CE-0148 (Dequeue.bounded(0) zero-capacity FIFO), kernel runs
    `CatsEffectInLean.Proofs.Phase8.DequeueZeroFifo,
    -- batch 8.14, track N9: CE-0148 fixed twin (variant 71, review 33 N3), kernel runs
    `CatsEffectInLean.Proofs.Phase8.DequeueZeroFifoFixed,
    -- batch 8.14, track N9: CE-0149 (Hotswap#swap returns another fiber's resource), witness,
    -- wrong function (kernel runs HotswapSwapOwnRuns/R_*, in chunks)
    `CatsEffectInLean.Proofs.Phase8.HotswapSwapOwn,
    -- batch 8.15, track N10: CE-0149 fixed twin (variant 51, the one-lock swap of v3.6.4; review
    -- 34 N3) on the refuting inputs (kernel runs HotswapSwapOwnRuns/R_fix_*, in chunks)
    `CatsEffectInLean.Proofs.Phase8.HotswapSwapOwnFixed,
    -- batch 8.12, track Q7: queue cells as a list (QueueFamL), the Async op and root chains,
    -- std.Queue.Async.seqSpec (import Lean)
    `CatsEffectInLean.Proofs.Phase8.QueueFamL,
    `CatsEffectInLean.Proofs.Phase8.QueueAsyncFam,
    `CatsEffectInLean.Proofs.Phase8.QueueAsyncSpec,
    -- batch 8.13, track Q8: ranked progress lemma (MultiFiberProg), the queue harness has a
    -- halting run (QueueProgPos, QueueProg), progress per kind and twinSeq false in the model
    -- (QueueTwinSeq) (import Lean)
    `CatsEffectInLean.Proofs.Phase8.MultiFiberProg,
    `CatsEffectInLean.Proofs.Phase8.QueueProgPos,
    `CatsEffectInLean.Proofs.Phase8.QueueProg,
    `CatsEffectInLean.Proofs.Phase8.QueueTwinSeq,
    -- batch 8.14, track Q9: std.Queue.twinSeq.ordinary (strict trace reading evs in the Q6/Q7 core)
    `CatsEffectInLean.Proofs.Phase8.QueueTwinSeqOrdinary,
    -- batch 8.15, track Q10: std.Queue.twinSeq.finite (bounded and dropping pairs, no bound on adds)
    `CatsEffectInLean.Proofs.Phase8.QueueTwinSeqFinite,
    -- batch 8.16, track Q11: the one-child coupling core generic in the harness (OneChildHarness),
    -- the Queue instance (QueueHI), the Dequeue instance and root starts (DequeueHI, import Lean)
    `CatsEffectInLean.Proofs.Phase8.OneChildHarness,
    `CatsEffectInLean.Proofs.Phase8.QueueHI,
    `CatsEffectInLean.Proofs.Phase8.DequeueHI]

lean_exe audit_heavy where
  srcDir := "tools"
  root := `Audit.MainHeavy

-- Random-schedule smoke test of the `parTraverseN` statements (Phase 6, batch 6.3).
-- `lake exe ptsmoke [runs]`. Test code, not part of the library.
lean_exe ptsmoke where
  srcDir := "tools"
  root := `PtSmoke.Main

-- Phase 8 batch 8.6, track N: random search of `parTraverseNWorkersFinished` (CE-0142) on v3.7.1
-- and on the fixed twin `Model/ParTraverseFixed.lean`. `lake exe ptfinsmoke [runs] [base]`.
-- Test code, not part of the library.
lean_exe ptfinsmoke where
  srcDir := "tools"
  root := `PtFinSmoke.Main

-- Random-schedule smoke test of the `Queue` statements (Phase 7, track Q).
-- `lake exe qsmoke [cases] [runs] [seed]`. Test code, not part of the library.
lean_exe qsmoke where
  srcDir := "tools"
  root := `QSmoke.Main

-- Random-schedule smoke test of the `Dequeue`/`PQueue` statements (Phase 7, track D).
-- `lake exe dqsmoke [cases] [runs] [seed]`. Test code, not part of the library.
lean_exe dqsmoke where
  srcDir := "tools"
  root := `DqSmoke.Main

-- Random-schedule smoke test of the `Semaphore`/`Mutex` statements (Phase 7, track S).
-- `lake exe semsmoke [runs]`. Test code, not part of the library.
lean_exe semsmoke where
  srcDir := "tools"
  root := `SemSmoke.Main

-- Phase 7, track V: random-schedule smoke test of the `Supervisor` statements
-- (`Props/Phase7/Supervisor.lean`) and the wrong variants of the mirror. Not a default target.
lean_exe supsmoke where
  srcDir := "tools"
  root := `SupSmoke.Main

-- Phase 7, track A: random-schedule smoke test of the `AtomicCell` statements
-- (`Props/Phase7/AtomicCell.lean`) and the wrong variants of the mirror. Not a default target.
lean_exe acsmoke where
  srcDir := "tools"
  root := `AcSmoke.Main

-- Phase 7, track P7D: Dispatcher smoke test
lean_exe dispsmoke where
  srcDir := "tools"
  root := `DispSmoke.Main

-- Phase 7, track H: random-schedule smoke test of the `Hotswap` statements
-- (`Props/Phase7/Hotswap.lean`), the fixed twin and the battery variants. Not a default target.
lean_exe hssmoke where
  srcDir := "tools"
  root := `HsSmoke.Main

-- Phase 8, track E: random search of the CountDownLatch and CyclicBarrier statements (the checks
-- of test/Phase7/LatchSmoke.lean with a run count and a first run index). Not a default target.
lean_exe latchsmoke where
  srcDir := "tools"
  root := `LatchSmoke.Main

-- Phase 8, track E: random search of the memoize statements (test/Phase6/MemoizeSmoke.lean with a
-- schedule count, a first seed and a schedule length). Not a default target.
lean_exe memosmoke where
  srcDir := "tools"
  root := `MemoSmoke.Main

-- Phase 8 batch 8.7, track N2: random search of the `timeoutTo` uncancelable-source statements
-- (CE-0143 class `d = 0`, open entry `d > 0`) with a wrong `timeoutTo`. Not a default target.
lean_exe tosmoke where
  srcDir := "tools"
  root := `TimeoutSmoke.Main

-- Phase 8 batch 8.8, track N3: random search of core.IODeferred.completeOnceWakesAll
-- (Props/Phase8/DeferredOnce.lean). Not a default target.
lean_exe dsmoke where
  srcDir := "tools"
  root := `DeferredSmoke.Main

-- Phase 8, track E: random search of the guarantee/bracket finalizer claims (harness of
-- decision 54, random user code and schedules). Not a default target.
lean_exe bracketsmoke where
  srcDir := "tools"
  root := `BracketSmoke.Main

-- Phase 8, track E: random search of two open MonadCancel laws at IO (exact outcome sets of
-- random closed programs). Not a default target.
lean_exe lawsmoke where
  srcDir := "tools"
  root := `LawSmoke.Main

-- Phase 8 batch 8.2, track G: random search of two open EqvP twins of the bracket mirror
-- (guaranteeIsGuaranteeCase, bracketFull pureUse; exact outcome sets of random closed programs).
-- Not a default target.
lean_exe twinsmoke where
  srcDir := "tools"
  root := `TwinSmoke.Main

-- Phase 8 batch 8.2, track G: random search of the three open Resource statements (use,
-- flatMap order, Resource.eval cancelable). Not a default target.
lean_exe ressmoke where
  srcDir := "tools"
  root := `ResSmoke.Main

-- Phase 8 batch 8.2, track G: random search of the two open MapRef statements (seqSpec,
-- noLostUpdate; script generator, random schedules). Not a default target.
lean_exe mrsmoke where
  srcDir := "tools"
  root := `MrSmoke.Main

-- Phase 8 batch 8.2, track G: the checks of FatalRaise.v371_nonFatal over many error codes
-- (SyncIO fatalTwin.nonFatal). Not a default target.
lean_exe fatalsmoke where
  srcDir := "tools"
  root := `FatalSmoke.Main
