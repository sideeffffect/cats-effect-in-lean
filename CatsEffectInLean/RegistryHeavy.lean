import CatsEffectInLean.Registry

/-!
# Registry of heavy proofs (decision 55)

Entries whose proofs take more than about 5 minutes to check. Their proof modules are in the
lean_lib `HeavyProofs` (`lakefile.lean`), not in the default target, so `lake build` and
`lake check` of the main CI job do not build them. Same `Entry` type as `Registry.lean`.

This module is light: it imports no heavy proof. So a theorem is named with a single backtick
and its full name (no compile-time check). The checks are in the audit:

* Main CI job (`lake exe audit`): every check of `Registry.lean`; for the entries here all
  checks that need no heavy module (id, rows, `prop`, status/theorem/bug consistency, ids
  unique across both registries, rows exist and name the entry back). A `modelled` row that
  only a heavy entry settles is **deferred**: the main job does not count it as checked.
* Heavy CI job (`scripts/check_heavy_proofs.sh`, `lake exe audit_heavy`): builds the heavy
  modules one Lean process at a time, then audits both registries in full (theorem exists,
  exact type, module, axioms) and runs the full inventory cross-check, deferred rows included.

So every check of the old single registry still runs on every push, in one of the two jobs.
-/

namespace CatsEffectInLean

/-- The modules with the heavy proofs (roots of lean_lib `HeavyProofs`). The heavy audit
imports them. -/
def heavyModules : Array Lean.Name := #[`CatsEffectInLean.Proofs.Phase6.RaceLaw,
  `CatsEffectInLean.Proofs.Phase7.DispatcherBattery,
  -- decision 69: kernel-heavy witness, battery and example modules (see lakefile.lean)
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
  -- Phase 7, track A (decision 69 layout)
  `CatsEffectInLean.Proofs.Phase7.AtomicCellBatteryA,
  `CatsEffectInLean.Proofs.Phase7.AtomicCellBatteryB,
  `CatsEffectInLean.Proofs.Phase7.AtomicCellBatteryC,
  `CatsEffectInLean.Proofs.Phase7.AtomicCellWitness,
  `CatsEffectInLean.Proofs.Phase7.AtomicCellWitnessConc,
  `CatsEffectInLean.Proofs.Phase7.AtomicCellTwin,
  -- Phase 7, track H: Hotswap refutation (CE-0100), witnesses, battery (kernel runs HotswapRuns/R_*, in chunks)
  `CatsEffectInLean.Proofs.Phase7.HotswapBattery,
  -- Phase 7, track D: Dequeue/PQueue battery and witnesses (decision 69 layout)
  `CatsEffectInLean.Proofs.Phase7.DequeueBatteryA,
  `CatsEffectInLean.Proofs.Phase7.DequeueBatteryB,
  `CatsEffectInLean.Proofs.Phase7.DequeueBatteryC,
  `CatsEffectInLean.Proofs.Phase7.DequeueWitness,
  `CatsEffectInLean.Proofs.Phase7.DequeueTwin,
  -- Phase 7, batch 7.4, track M (MapRef)
  `CatsEffectInLean.Proofs.Phase7.MapRefBatteryA,
  `CatsEffectInLean.Proofs.Phase7.MapRefBatteryB,
  `CatsEffectInLean.Proofs.Phase7.MapRefWitness,
  -- Phase 8, track E: CE-0141
  `CatsEffectInLean.Proofs.Phase8.RacePairReport,
  -- Phase 8, batch 8.3, track P2: std.Semaphore.seqSpec (14 symbolic segments, 4:40 min, 2.5 GB)
  `CatsEffectInLean.Proofs.Phase8.SemSeqSpec,
  -- Phase 8, batch 8.4, track P3: std.AtomicCell.seqSpec (23 symbolic segments per implementation)
  `CatsEffectInLean.Proofs.Phase8.ACSeqK0,
  `CatsEffectInLean.Proofs.Phase8.ACSeqK1,
  `CatsEffectInLean.Proofs.Phase8.ACSeqSpec,
  -- track K (review batch 23 C4): the proofs that use the tactics of SymRun / SyncHandoffTactic
  -- (import Lean); in the default target they put the Lean library in the paranoid export
  `CatsEffectInLean.Proofs.Phase8.MutexSeqSpec,
  `CatsEffectInLean.Proofs.Phase8.SyncHandoff,
  -- batch 8.5, track P4: MultiFiber.outcomes_of_spec (imports SingleFiber, heavy since track K)
  `CatsEffectInLean.Proofs.Phase8.MultiFiber,
  -- batch 8.6, track Q: MChain, msym_run / msym_eq (import Lean), Queue harness join root
  `CatsEffectInLean.Proofs.Phase8.MChain,
  `CatsEffectInLean.Proofs.Phase8.MSymRun,
  `CatsEffectInLean.Proofs.Phase8.JoinRoot,
  -- batch 8.7, track Q2: child-side queue script segments, free capacity (msym_run_q, import Lean)
  `CatsEffectInLean.Proofs.Phase8.QueueChild,
  -- batch 8.8, track Q3: child start/end/cede, root join positions, drain loop, Synchronous
  `CatsEffectInLean.Proofs.Phase8.QueueSegs,
  -- batch 8.9, track Q4: family chains, fsym_run (import Lean), child ops as family chains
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
  -- batch 8.12, track N7: CE-0147 refutation (Dispatcher runs, kernel in chunks)
  `CatsEffectInLean.Proofs.Phase8.DispatcherFuture,
  -- batch 8.13, track N8: std.Dispatcher.futureHoldsResult witnesses and wrong functions
  `CatsEffectInLean.Proofs.Phase8.DispatcherValue,
  -- batch 8.13, track N8: CE-0148 refutation (Dequeue.bounded(0) zero-capacity FIFO)
  `CatsEffectInLean.Proofs.Phase8.DequeueZeroFifo,
  -- batch 8.14, track N9: CE-0148 fixed twin (variant 71); CE-0149 refutation, witness, wrong function
  `CatsEffectInLean.Proofs.Phase8.DequeueZeroFifoFixed,
  `CatsEffectInLean.Proofs.Phase8.HotswapSwapOwn,
  -- batch 8.15, track N10: CE-0149 fixed twin (variant 51, review 34 N3)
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

/-- The heavy registry. -/
def registryHeavy : List Entry := [
  { id := "laws.GenSpawnLaws.uncancelableRaceNotInherited.IO"
    rows := ["laws.GenSpawnLaws.uncancelableRaceNotInherited", "core.IO.race", "kernel.GenSpawn.race"]
    prop := ``Props.Phase6.Race.uncancelableRaceNotInherited
    status := .proven
    thm := `CatsEffectInLean.Proofs.Phase6.RaceLaw.uncancelableRaceNotInherited_proven
    note := "Closed law (no input) under EqvP (all PChoice schedules, default Config, IOFiber \
      mask model). Proof by certificates (Proofs/Lemmas/CertP.lean, generator tools/CertGen): \
      left side exactly 4,441 states (closed), right side 45; every observation of both sides is \
      blocked with empty trace, refs and reports. Kernel check in 49 chunks \
      (Proofs/Phase6/RaceLawChunks*.lean), about 30 min; heavy registry (decision 55). Only the \
      law row is modelled; race itself needs the open leak entries." },
  { id := "std.Dispatcher.awaitDrains"
    rows := ["std.Dispatcher.parallel#2", "std.Dispatcher.sequential#2", "std.Dispatcher.unsafeToFutureCancelable", "std.Dispatcher.unsafeRunAndForget", "std.Dispatcher.Worker.run", "std.Dispatcher.Worker.apply", "std.Dispatcher.Executor.parallel", "std.Dispatcher.Executor.inplace"]
    prop := ``Props.Phase7.Dispatcher.dispAwaitDrains
    status := .refuted
    thm := `CatsEffectInLean.Proofs.Phase7.DispatcherBattery.dispAwaitDrains_refuted
    bug := some "bugs/CE-0091.yaml"
    note := "Phase 7, track P7D: await = true, pure effects submitted by the use body: a done root is Succeeded(()) and every effect ran to its end (Scaladoc DP:130-133, :160-163; issue #3506; the sequential drain test). Refuted (CE-0091): parallel(await = true), one effect submitted with unsafeToFutureCancelable, FIFO schedule (run R15, 216 micro-steps, kernel in chunks): the root is done, the effect never ran: the Worker finalizer offers the PoisonPill behind the registration, the executor Supervisor closes before the worker takes it, supervise raises IllegalStateException. Fixed twin 31 (the Worker finalizer waits until the worker took the pill): the effect runs (awaitDrains_twin31, R16). sequential meets it (awaitDrains_sat, R01). Wrong functions: 1, 3, 9, 11, 13, 16 (DispatcherBattery). Heavy (decision 55: the run needs about 2 min and 5.6 GB per chunk)." },
  { id := "std.Dispatcher.noLostSubmission"
    rows := ["std.Dispatcher.parallel#2", "std.Dispatcher.sequential#2", "std.Dispatcher.unsafeToFutureCancelable", "std.Dispatcher.unsafeToFuture", "std.Dispatcher.Worker.run", "std.Dispatcher.Worker.apply", "std.Dispatcher.Executor.parallel", "std.Dispatcher.UnsafeAsyncQueue.unsafeOffer", "std.Dispatcher.UnsafeAsyncQueue.take"]
    prop := ``Props.Phase7.Dispatcher.dispNoLostSubmission
    status := .refuted
    thm := `CatsEffectInLean.Proofs.Phase7.DispatcherBattery.dispNoLostSubmission_refuted
    bug := some "bugs/CE-0090.yaml"
    note := "Phase 7, track P7D: await = true, pure effects submitted by the use body and by a fiber the body starts; the root joins that fiber after use returned (review batch 16, B1). When the root is done, every accepted submission (it returned: accepted) has run to its end; a rejected or never-made submission claims nothing (review batch 17, B2: the former conclusion threw-or-ran was false for every Dispatcher with c = IO.canceled). Scaladoc DP:130-133. Refuted (CE-0090): parallel(await = true), schedule sched 18 300 (run R32, 370 micro-steps): the body effect runs, the release waits for it, the concurrent submission passes the doneR check, returns (accepted, kernel fact ce0090_accepted_never_run), is queued behind the PoisonPill and never runs. Fixed twin 32 (doneR set before the pill, and the Worker finalizer waits for the pill): the conclusion holds on the same input and schedule (noLost_twin32, R33: task 0 accepted and ran; task 1 threw, not accepted). Satisfiable (noLost_sat, R34: task 0 accepted and ran). A Dispatcher that rejects every submission meets this statement vacuously; its success companion is std.Dispatcher.awaitDrains (submit raises, variant 1, breaks it: awaitDrains_v1, run R02). Heavy (decision 55)." },
  { id := "std.Hotswap.releaseOnce"
    rows := ["std.NonEmptyHotswap.apply", "std.NonEmptyHotswap.empty", "std.NonEmptyHotswap.swap", "std.NonEmptyHotswap.get", "std.NonEmptyHotswap.NonEmptyHotswapOptionalResourcesOpt.getOpt", "std.NonEmptyHotswap.NonEmptyHotswapOptionalResourcesOpt.clear", "std.Hotswap.apply", "std.Hotswap.create", "std.Hotswap.swap", "std.Hotswap.get", "std.Hotswap.clear"]
    prop := ``Props.Phase7.Hotswap.hsReleaseOnce
    status := .«open»
    note := "Phase 7, track H: in every state each acquired resource instance has at most one release (kind 0 NonEmptyHotswap(res), 1 NonEmptyHotswap.empty, 2 Hotswap.create, 3 Hotswap(res); user resources applyFull with user acquire (polled) and release programs; fiber scripts of swap, get.use, getOpt.use, clear with user lease bodies; cancels; late ops on the saved hotswap after the close; any WellFormed user programs, all PChoice schedules). Scaladoc NH:62-64 ('no resources will be leaked'). Satisfiable (CatsEffectInLean.Proofs.Phase7.HotswapBattery.seqSpec_sat, run w6: one instance, released once). Wrong functions: swap releases the old resource twice (seqSpec_v8 via statement 6), final finalizer twice (seqSpec_v4). Open: needs a state invariant over Step/SchedP. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      hssmoke 400 11000000 v0: 0 violations of the open entries (statement 4 = CE-0100 in \
      34 runs); fixed twin 0 violations; the battery variants break their statements in \
      20 runs except 11 and 19 (no lock in get/getOpt: 0 of 200 for leaseSafe, old \
      schedules 0 and 1 of 200; the kernel battery breaks them)." },
  { id := "std.Hotswap.noLeak"
    rows := ["std.NonEmptyHotswap.apply", "std.NonEmptyHotswap.empty", "std.NonEmptyHotswap.swap", "std.NonEmptyHotswap.get", "std.NonEmptyHotswap.NonEmptyHotswapOptionalResourcesOpt.getOpt", "std.NonEmptyHotswap.NonEmptyHotswapOptionalResourcesOpt.clear", "std.Hotswap.apply", "std.Hotswap.create", "std.Hotswap.swap", "std.Hotswap.get", "std.Hotswap.clear"]
    prop := ``Props.Phase7.Hotswap.hsNoLeak
    status := .«open»
    note := "Phase 7, track H: when the root is done, every acquired instance was released exactly once, also when acquire, release or a lease body raises or is canceled (kind 0 NonEmptyHotswap(res), 1 NonEmptyHotswap.empty, 2 Hotswap.create, 3 Hotswap(res); user resources applyFull with user acquire (polled) and release programs; fiber scripts of swap, get.use, getOpt.use, clear with user lease bodies; cancels; late ops on the saved hotswap after the close; any WellFormed user programs, all PChoice schedules). Scaladoc NH:27-30, :62-64, :69-70. Satisfiable (seqSpec_sat, run w6). Wrong function: the final finalizer drops the release (variant 3, seqSpec_v3 via statement 6). Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      hssmoke 400 11000000 v0: 0 violations of the open entries (statement 4 = CE-0100 in \
      34 runs); fixed twin 0 violations; the battery variants break their statements in \
      20 runs except 11 and 19 (no lock in get/getOpt: 0 of 200 for leaseSafe, old \
      schedules 0 and 1 of 200; the kernel battery breaks them)." },
  { id := "std.Hotswap.leaseSafe"
    rows := ["std.NonEmptyHotswap.apply", "std.NonEmptyHotswap.empty", "std.NonEmptyHotswap.swap", "std.NonEmptyHotswap.get", "std.NonEmptyHotswap.NonEmptyHotswapOptionalResourcesOpt.getOpt", "std.NonEmptyHotswap.NonEmptyHotswapOptionalResourcesOpt.clear", "std.Hotswap.apply", "std.Hotswap.create", "std.Hotswap.swap", "std.Hotswap.get", "std.Hotswap.clear"]
    prop := ``Props.Phase7.Hotswap.hsLeaseSafe
    status := .«open»
    note := "Phase 7, track H: no get/getOpt lease starts on a released instance, and no release starts while a lease on the instance is open (kind 0 NonEmptyHotswap(res), 1 NonEmptyHotswap.empty, 2 Hotswap.create, 3 Hotswap(res); user resources applyFull with user acquire (polled) and release programs; fiber scripts of swap, get.use, getOpt.use, clear with user lease bodies; cancels; late ops on the saved hotswap after the close; any WellFormed user programs, all PChoice schedules). Scaladoc NH:66-67, :75-77 ('guarantees that it will not be released while it is being used'). Satisfiable (leaseSafe_sat, run w3: a lease that cedes and a concurrent swap). Wrong functions: get without the lock (leaseSafe_v11), getOpt without the lock (leaseSafe_v19). Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      hssmoke 400 11000000 v0: 0 violations of the open entries (statement 4 = CE-0100 in \
      34 runs); fixed twin 0 violations; the battery variants break their statements in \
      20 runs except 11 and 19 (no lock in get/getOpt: 0 of 200 for leaseSafe, old \
      schedules 0 and 1 of 200; the kernel battery breaks them)." },
  { id := "std.Hotswap.swapOrder"
    rows := ["std.NonEmptyHotswap.apply", "std.NonEmptyHotswap.empty", "std.NonEmptyHotswap.swap", "std.NonEmptyHotswap.get", "std.NonEmptyHotswap.NonEmptyHotswapOptionalResourcesOpt.getOpt", "std.NonEmptyHotswap.NonEmptyHotswapOptionalResourcesOpt.clear", "std.Hotswap.apply", "std.Hotswap.create", "std.Hotswap.swap", "std.Hotswap.get", "std.Hotswap.clear"]
    prop := ``Props.Phase7.Hotswap.hsSwapOrder
    status := .«open»
    note := "Phase 7, track H: user acquires pure, no clear in the scripts, no cancels: every release before the end of the use body happens while another instance is live (the diagram NH:35-43: r2 acquired, then r1 released). Other inputs as above. Reason for each hypothesis (each removes a case that the diagram does not cover; none is a Scaladoc precondition): no clear: clear releases the current instance with nothing live (HS:81-87, NH:180), correct behaviour; no cancels: with kinds 1 and 2 a swap canceled while it waits for the lock releases its own next (onCancel(Resource.eval(fin)), NH:121-129) with nothing live, correct behaviour; pure acquires (as): keeps the statement on the success path of the diagram, where every swap acquires next (an acquire that raises or cancels itself gives no new instance and no swap); this hypothesis narrows the statement and is not known to be needed for its truth. Companion: std.Hotswap.seqSpec fixes the order acq next, then rel old, for one fiber, and rejects the wrong function never release (which meets this statement). Satisfiable (swapOrder_sat, run w5: two concurrent swaps). Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      hssmoke 400 11000000 v0: 0 violations of the open entries (statement 4 = CE-0100 in \
      34 runs); fixed twin 0 violations; the battery variants break their statements in \
      20 runs except 11 and 19 (no lock in get/getOpt: 0 of 200 for leaseSafe, old \
      schedules 0 and 1 of 200; the kernel battery breaks them)." },
  { id := "std.Hotswap.seqSpec"
    rows := ["std.NonEmptyHotswap.apply", "std.NonEmptyHotswap.empty", "std.NonEmptyHotswap.swap", "std.NonEmptyHotswap.get", "std.NonEmptyHotswap.NonEmptyHotswapOptionalResourcesOpt.getOpt", "std.NonEmptyHotswap.NonEmptyHotswapOptionalResourcesOpt.clear", "std.Hotswap.apply", "std.Hotswap.create", "std.Hotswap.swap", "std.Hotswap.get", "std.Hotswap.clear"]
    prop := ``Props.Phase7.Hotswap.hsSeqSpec
    status := .«open»
    note := "Phase 7, track H: one fiber script, all user programs pure, no late ops, any kind: the run ends Succeeded(()) and the log (acquires, releases, op results) equals the sequential spec seqLog (swap acquires the new resource, then releases the old; get gives the current resource, Some/None for the Option kinds; clear releases; Hotswap#swap returns the new R; the close releases the current). Decision 63 success companion. Satisfiable (seqSpec_sat, run w6). Battery: variants 1-10, 12-18, 20 break it (HotswapBattery.seqSpec_v*). Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      hssmoke 400 11000000 v0: 0 violations of the open entries (statement 4 = CE-0100 in \
      34 runs); fixed twin 0 violations; the battery variants break their statements in \
      20 runs except 11 and 19 (no lock in get/getOpt: 0 of 200 for leaseSafe, old \
      schedules 0 and 1 of 200; the kernel battery breaks them)." },
  { id := "std.Hotswap.noDeadlock"
    rows := ["std.NonEmptyHotswap.apply", "std.NonEmptyHotswap.empty", "std.NonEmptyHotswap.swap", "std.NonEmptyHotswap.get", "std.NonEmptyHotswap.NonEmptyHotswapOptionalResourcesOpt.getOpt", "std.NonEmptyHotswap.NonEmptyHotswapOptionalResourcesOpt.clear", "std.Hotswap.apply", "std.Hotswap.create", "std.Hotswap.swap", "std.Hotswap.get", "std.Hotswap.clear"]
    prop := ``Props.Phase7.Hotswap.hsNoDeadlock
    status := .refuted
    thm := `CatsEffectInLean.Proofs.Phase7.HotswapBattery.hsNoDeadlock_refuted
    bug := some "bugs/CE-0100.yaml"
    note := "Phase 7, track H: all user programs pure, any kind, fiber scripts, cancels and late ops: every stopped run is Succeeded(()), every late op gives the documented IllegalStateException (swap/clear: 'Cannot swap after finalization', NH:69-70, HS:83-86; get/getOpt: 'Hotswap already finalized'), every fiber op succeeds (a Hotswap#swap may give NoSuchElementException under a concurrent clear). Refuted (CE-0100): NonEmptyHotswap(res 0), empty body, late get then late swap, FIFO schedule (run ref, 156 micro-steps): get raises but keeps its semaphore permit, swap acquires resource 1 and waits for acquireN(Long.MaxValue) forever: blocked (CatsEffectInLean.Proofs.Phase7.HotswapBattery.ce0100_blocked). Fixed twin 50 (get gives the permit back before it raises): the conclusion holds on the same input (noDeadlock_twin50). Satisfiable (noDeadlock_sat, run w4). Heavy (decision 55: runs checked in chunks of 70 micro-steps, about 35 s and 4.4 GB each)." },
  { id := "core.IO.racePair.loserReported"
    rows := ["core.IO.racePair", "core.IO.start", "core.IOFiber.done", "core.IOFiber.runLoop.Start", "core.IOFiber.runLoop.RacePair"]
    prop := ``Props.Phase8.RacePairReport.racePairLoserReported
    status := .refuted
    thm := `CatsEffectInLean.Proofs.Phase8.RacePairReport.racePairLoserReported_refuted
    bug := some "bugs/CE-0141.yaml"
    note := "Phase 8, track E (twin candidate of decisions 24/25): for every WellFormedIO user code, program fb and continuation w that ignores the fiber handle, an error that start(fb) >> w can report (IOFiber.done :1099-1103, reportUnhandledFiberErrors on) can also be reported by racePair(IO.unit, fb) >> w (the loser is a Fiber the caller holds, like a start fiber). Refuted (CE-0141): fb = raiseError(E7), w = IO.unit: the start side reports E7 (schedule startCs, kernel run), the exact racePair outcome set (outcomesPList, all PChoice schedules) has no report: the race callback stays on the loser and counts as a receiver. Fixed twin (review batch 21, C3): Proofs/Phase8/RacePairReportFixed.lean (TwinChecks, kernel): the fixed scheduler step tickPFixed = clearDecided ∘ tickP (clear the loser's race callback once the race ContState holds a result; Model/Step.lean unchanged) reports E7 on the refuting input, v3.7.1 does not on the same schedule; guards: a succeeding loser is never reported (93 schedules), a joined failed loser can end with no report. Heavy (decision 69: 158 s, 13.7 GB)." },
  { id := "std.Semaphore.seqSpec"
    rows := ["std.Semaphore.apply", "std.Semaphore.acquireN", "std.Semaphore.acquire", "std.Semaphore.releaseN",
      "std.Semaphore.release", "std.Semaphore.tryAcquireN", "std.Semaphore.tryAcquire", "std.Semaphore.available",
      "std.Semaphore.count", "std.Semaphore.permit"]
    prop := ``Props.Phase7.Semaphore.semSeqSpec
    status := .proven
    thm := `CatsEffectInLean.Proofs.Phase8.SemSeq.semSeqSpec_proven
    note := "Sequential specification (review batch 14, B1): one fiber runs any script of acquireN, \
      releaseN, tryAcquireN, available, count, permit.use(_ => available) on Semaphore(k) and records \
      every answer; the answers equal the spec semSpec (tryAcquireN true exactly when n <= available, \
      S:41-43, S:79-80; available, count = permits; acquireN/permit block when not enough permits) and the run \
      ends Succeeded(()) or blocked exactly where the spec blocks. All k, scripts and schedules; no \
      user code. The model meets it on all 585 scripts of length <= 3 over 8 ops, for each k in {0, 1, 2} \
      (evaluation only, smoke; not kernel-checked). Satisfiable (semSeqSpec_satisfiable: true and false answers, blocks). Wrong functions: \
      the honest tryAcquire/tryAcquireN drop (answers false, no effect) breaks it \
      (SemaphoreBattery.tryAcquire_honestDrop, tryAcquireN_honestDrop, kernel). Proven (Phase 8 batch \
      8.3, track P2) for all k, scripts and PChoice schedules, as std.Mutex.lock.seqSpec: the \
      single-fiber schedule lemma SingleFiber.outcomes_of_good and 14 segments over families with the \
      permits p, the rest of the script, the Deferred table, the trace and the op argument m + 1 free \
      (one per op and branch: n = 0, n <= p with hypothesis, n > p blocked, permit with 1 <= p or \
      blocked), each closed by sym_run (a hypothesis decides the Decidable instance of n <= permits) and \
      checked by the kernel. Real library (spikes/sem-seq): 5655 runs (k in 0..2, all scripts of \
      length <= 3 over 12 ops), FIFO, TestControl 2 seeds and the default runtime, all meet the statement \
      on v3.7.1 and series/3.x 3.7.1-89-de84c01. Heavy (decision 69: 4:40 min, 2.5 GB)." },
  { id := "std.AtomicCell.seqSpec"
    rows := ["std.AtomicCell.get", "std.AtomicCell.set", "std.AtomicCell.modify", "std.AtomicCell.evalModify", "std.AtomicCell.update", "std.AtomicCell.evalUpdate", "std.AtomicCell.getAndUpdate", "std.AtomicCell.evalGetAndUpdate", "std.AtomicCell.updateAndGet", "std.AtomicCell.evalUpdateAndGet", "std.AtomicCell.getAndSet", "std.AtomicCell.apply", "std.AtomicCell.ApplyPartiallyApplied.of", "std.AtomicCell.ApplyPartiallyApplied.empty", "std.AtomicCell.CommonImpl.modify", "std.AtomicCell.CommonImpl.evalUpdate", "std.AtomicCell.CommonImpl.evalGetAndUpdate", "std.AtomicCell.CommonImpl.evalUpdateAndGet", "std.AtomicCell.ConcurrentImpl.get", "std.AtomicCell.ConcurrentImpl.set", "std.AtomicCell.ConcurrentImpl.evalModify", "std.AtomicCell.AsyncImpl.get", "std.AtomicCell.AsyncImpl.set", "std.AtomicCell.AsyncImpl.evalModify"]
    prop := ``Props.Phase7.AtomicCell.acSeqSpec
    status := .proven
    thm := `CatsEffectInLean.Proofs.Phase8.ACSeq.acSeqSpec_proven
    note := "Phase 7, track A. One fiber runs a script of every operation on a cell made by of or empty, either implementation (AsyncImpl, ConcurrentImpl), and records each answer (attempt) in the trace; update functions and effects are a behaviour table (pure +n, raise; effects that emit a marker, cede j times, then return or raise). Claim: every run that stops ends Succeeded(final value) with exactly the trace of seqSpec (AtomicCell.scala:50-112 method docs; one marker per effect: evalUpdate runs its function only once, :76-79). All scripts in the domain, fuel and PChoice schedules. Satisfiable (AtomicCellWitness.seq_sat; every operation alone: v0_*). Decision 63 battery: all 46 meaningful variants break it (AtomicCellBattery{A,B,C}.all_checks; table in AtomicCellWitness). Proven (Phase 8 batch 8.4, track P3) for both implementations, both \
      factories, every init and every script in the domain, all fuel and PChoice schedules: the \
      single-fiber schedule lemma, halt form (SingleFiber.halts_of_good; a cede of the one fiber is a \
      CStep: the fiber yields and the next pick resumes it), the boundary families bnd k a rest ds out \
      (ACSeqDefs) and 23 segments per implementation (ACSeqK0, ACSeqK1), each closed by sym_run_ac (the \
      sym_run of track P2 with the dispatcher profile of envB; the function id f free with the \
      hypothesis BH.ofId? f = some h) and checked by the kernel; an effect that cedes j times: the run to \
      the cede loop, cfLoop (induction on j over cfStep), then the end of the behaviour; the case \
      analysis of stepSpec in ACSeqStep.stepSeg. Real library (spikes/atomiccell-seq): 32288 runs (k in \
      0..1, fac in 0..1, init in {0, 5}, scripts of length <= 3 over 15 ops and <= 2 over 25 ops), FIFO, \
      TestControl 2 seeds and the default runtime, all meet the statement on v3.7.1 and series/3.x \
      3.7.1-89-de84c01. Heavy (decision 69: ACSeqK0 20:44 min, ACSeqK1 20:18 min, 2.0 GB each; ACSeqSpec 1 s)." },
  { id := "std.Mutex.lock.seqSpec"
    rows := ["std.Mutex.apply", "std.Mutex.lock", "std.Mutex.ConcurrentImpl.lock", "std.LockQueue.lock"]
    prop := ``Props.Phase7.Semaphore.mutexSeqSpec
    status := .proven
    thm := `CatsEffectInLean.Proofs.Phase8.MutexSeq.mutexSeqSpec_proven
    note := "Sequential specification (review batch 14, B1): one fiber runs a script of lock.use(_ => ()) \
      and lock.use(_ => lock.use(_ => ())); every lock.use on a free lock succeeds, and the nested one \
      deadlocks as Mutex.scala:41-42 documents (blocked). All scripts and schedules; no user code. \
      Satisfiable (mutexSeqSpec_satisfiable). Proven (Phase 8 batch 8.3, track P2) for all scripts and \
      all PChoice schedules: (i) the single-fiber schedule lemma SingleFiber.outcomes_of_good (with one \
      fiber a preemption only re-queues it; an invariant over the scheduler states), (ii) four segments \
      over families with the rest of the script, the Deferred table and the trace free (initSeg, lockSeg: \
      20 steps, one new WaitingCell, lock free again; nestedSeg: blocked; emptySeg: Succeeded(())), each \
      closed by the symbolic run tactic sym_run (Proofs/Phase8/SymRun) and checked by the kernel. Real \
      library (spikes/mutex-seq): 511 scripts of length <= 8, FIFO, TestControl 4 seeds and the default \
      runtime, all meet the statement on v3.7.1 and series/3.x 3.7.1-89-de84c01. Heavy registry (track K, review batch 23 C4): the tactic module imports Lean, and in the default target the whole Lean library entered the lake check --paranoid export (nanoda over 20 GB)." },
  { id := "std.Queue.Synchronous.tryHandoff"
    rows := ["std.Queue.synchronous", "std.Queue.Synchronous.tryTake", "std.Queue.Synchronous.tryOffer", "std.Queue.Synchronous.offer", "std.Queue.Synchronous.take"]
    prop := ``Props.Phase7.Queue.syncHandoff
    status := .proven
    thm := `CatsEffectInLean.Proofs.Phase8.SyncHandoff.syncHandoff_proven
    note := "Decision 63 gap (Synchronous#tryTake drops) and review batch 13 G1 (Synchronous#tryOffer always \
      false), closed: Scaladoc QueueSource tryTake (dequeue if one is available without fiber blocking), \
      QueueSink tryOffer (enqueue without semantically blocking) and synchronous (an element passes when a \
      taker and an offerer meet, both are freed, Queue.scala:139-148); code Queue.scala:274-290, :347-353 \
      hands the element over. A per-run claim over all schedules cannot tell a broken try* from one that ran \
      before the partner registered, so the statement uses the FIFO replay schedule: the waiting partner \
      suspends before the try* fiber starts. For every element x and fuel: tryTake = Some(x) (resp. tryOffer \
      = true and the taker took x), both joins Succeeded, root Succeeded. Satisfiable \
      (QueueWitness.syncHandoff_satisfiable). Wrong functions: tryTake drops (sync_tryTake_drops), tryOffer \
      always false (sync_tryOffer_false_breaks), tryOffer drops (sync_tryOffer_drops_handoff), kernel-checked. \
      Proven (Phase 8 track P): for every x and fuel; the run is a chain of 65 (A) and 75 (B) scheduler \
      states with x free (Proofs/Phase8/SyncHandoffA, SyncHandoffB, made by scripts/sync_handoff), each \
      step closed by the step_norm tactic (SyncHandoffTactic) and checked by the kernel. Real library \
      (spikes/sync-handoff/HandoffCheck.scala, FIFO executor = schedule []): 225 elements plus null, A and B \
      meet the statement on v3.7.1 and series/3.x 3.7.1-89-de84c01. Heavy registry (track K, review batch 23 C4): the tactic module imports Lean, and in the default target the whole Lean library entered the lake check --paranoid export (nanoda over 20 GB)." },
  { id := "std.Queue.Concurrent.seqSpec"
    rows := ["std.Queue.AbstractQueue.offer", "std.Queue.AbstractQueue.tryOffer", "std.Queue.AbstractQueue.take", "std.Queue.AbstractQueue.tryTake", "std.Queue.AbstractQueue.size", "std.Queue.synchronous", "std.Queue.Synchronous.offer", "std.Queue.Synchronous.tryOffer", "std.Queue.Synchronous.take", "std.Queue.Synchronous.tryTake", "std.Queue.Synchronous.size", "std.Queue.circularBuffer"]
    prop := ``Props.Phase7.Queue.concSeqSpec
    status := .proven
    thm := `CatsEffectInLean.Proofs.Phase8.QueueConcSpec.concSeqSpec_proven
    note := "Sequential specification (decision 63, review batch 12): one fiber runs any script of \
      offer/tryOffer/take/tryTake/size/cede, the root joins it, cancels it and drains; the trace and the \
      summary equal specRun, a FIFO queue with the factory's capacity rule (block, drop, circular, \
      unbounded, synchronous). All schedules. Checks every public operation, so an operation that raises, \
      hangs, drops or doubles its effect breaks it. All Concurrent kinds. Satisfiable (QueueWitness.seqSpec_satisfiable). Battery: \
      QueueBatteryConc (AbstractQueue, 18 rows), QueueBatterySync. Smoke: qsmoke (every kind). Status: PROVEN (batch 8.11, track Q6; last paragraph). History before batch 8.11 (the Open sentences are superseded): Phase 8 batch 8.4, track P3: not proven. The P2/P3 method (SingleFiber.halts_of_good, outcomes_of_good and sym_run segments) does not apply: the harness runs the script in a child fiber that the root starts and joins (runs k [s] [] (.join [0])), so two fibers are live and a PChoice can preempt either one. Missing lemma: a two-fiber schedule lemma for start-one-child-then-join (every PChoice run of the root's start and join around the child's script halts with the observation of the run where the child runs alone, then the root's join completes). Further missing: an invariant of the ScalaQueue state (the Ref holds a queue of the spec's contents and empty taker/offerer queues at every script boundary) for the bounded, dropping, circular, unbounded and synchronous kinds. Batch 8.5, track P4: the generic schedule lemma now exists: Proofs/Phase8/MultiFiber.lean, outcomes_of_spec (any number of fibers; obligations on one step, one resume of a ready task, one preemption, the start state and the halt; SingleFiber.outcomes_of_good is a special case: outcomes_of_good_via_spec). Still missing for this row: a MultiFiber.Spec instance for the start-one-child-then-join harness (run and idle predicates for the product of the root's join-protocol states and the child's script families, with a frame for the shared heap fields conts, handles, trace and ready, and the join callback of the child's done), and sym_run support for two-fiber families (MStep, goodRes_of_mStep). Batch 8.6, track Q: root side of the start-then-join protocol proven for any frame (any root resume tag, idle fiber entry, child entry, heap; Proofs/Phase8/JoinRoot.lean, heavy): j0_to_j8 (child not done: 8 MSteps from joinNext to the suspended contGet; one new cont cell in state waiting, one new handle, the join callback (handles, join s) on the child), rootWoken_resume (run() of the root after the join callback woke it: joined event, then joinNext on the empty join list), j0_done (child done before the join: joined at once), jn_to_cn (done child: cancelAllIO reaches the empty cancel list; then the kind-specific drain). Tools: Proofs/Phase8/MChain.lean (chains of MStep), Proofs/Phase8/MSymRun.lean (msym_run: MStep chains with a free frame; msym_eq: one equation, for example a resume). Still missing: the child side (the script run of each kind as MStep chains with a free frame for conts, handles and ready; a blocking take or offer adds a cont cell and a handle), the coupling invariant and the MultiFiber.Spec instance, and decoder copies with equality proofs for a free capacity (Obj.ofId?, famOf decode the object id). Open. Track Q continuation: child offer on boundedConc 1 runs by msym_run with a free frame (9 MSteps, stops at the script tail); with a free capacity the symbolic run does not finish (33 GB after 6 min): the object id with a free cap blocks Obj.ofId? / famOf. Blocker: an abstract queue-object decoder in the symbolic run (like decM / decB in SymRun.Ctx) with an equality proof for the real decoder. Notes: raw/project-decisions/2026-12-15-phase8-track-q-continuation-notes.md. Batch 8.7, track Q2: the probe above was scratch only (review batch 26 N6); it is now committed: Proofs/Phase8/QueueChild.lean (heavy), probe_offer_cap1 (boundedConc 1, real object id). The free-capacity blocker is solved: the object is a free id o with its decoder equations as hypotheses (QueueDec.DecQ: Obj.ofId? o = some (.abs k cap 0) and famOf o = some .abs; Proofs/Phase8/QueueDec.lean, light), and QueueDec.decQ_objId proves them for objId k cap 0 for all k, cap (no decoder copy). probe_offer_cap: offer on boundedConc cap with 0 < cap, real object id (48 s for the whole module, 1.7 GB; was 33 GB and not finished). Child segments with a free frame (resume tag, callbacks, fiber table, heap except refs), free cap and free contents: offer and tryOffer with room (any AbstractQueue kind), full bounded (offer blocks: suspended, no task enqueued; tryOffer false), full dropping, full circular (head dropped), take and tryTake with an element, tryTake on empty, size, take on empty (blocks). Still missing for this row: the end of the script (the child done step runs the join callback), cede, the Synchronous segments (decoder DecS is proven: decS_syncObjId), the other root join paths (child done between joinNext and joinReg: Right(outcome); between joinReg and contGet: the cont cell holds the value, no suspend), the root drain loop (induction over the contents), and the coupling invariant with the MultiFiber.Spec instance. Open. Notes: raw/project-decisions/2026-12-15-phase8-track-q2-notes.md. Batch 8.8, track Q3: the end states of offer_full_bounded_blocks and take_empty_blocks are now exact (review batch 27 N6; QueueChild.takeBlocked, offerBlocked). New segments, Proofs/Phase8/QueueSegs.lean (heavy), each for a free frame: child start (childNew_resume), child end (child_end_none, child_end_initial: the cont cell of the join goes from initial to the result; child_end_waiting: the cell was waiting, the root is woken and enqueued), cede (cede_seg, cede_resume), the root join positions jp1 to jp8 one MStep at a time with a free cell index and handle, the child done at jp1 to jp4 (joinReg returns Right) and the cell result at jp5 to jp7, the drain loop (dr_loop, induction over the contents, needs the size field equal to the list length), the Synchronous segments (s_tryOffer false, s_tryTake none, s_size 0, s_offer_blocks, s_take_blocks with exact end states) and the root start up to joinNext for each kind (root_init_boundedConc, unboundedConc, droppingConc, circular, synchronous). Still missing: the coupling invariant and the MultiFiber.Spec instance. Blocker (frame problem): both fibers append cont cells and handles; a preemption between the allocation of a fiber and its suspend lets the other fiber append its own cell, so the states in the middle of a segment are not instances of segments stated with h.conts ++ [cell]. Plan: state every position with the cell index and handle as free variables and the shared lists with free suffixes (conts = P ++ cell :: E), make the idle predicate the conjunction of a root view and a child view over one world, and prove that each segment step keeps the other fiber view (a robustness lemma like SingleFiber Param). About 150 positions (every op step of the child, 8 root positions). Open. Notes: raw/project-decisions/2026-12-15-phase8-track-q3-notes.md. Batch 8.9, track Q4: the frame problem is solved for the child ops and the root join. Family chains (Proofs/Phase8/FamChain.lean, heavy): every middle state of a segment is a function of a frame (child: resume tag, callbacks of its entry, fiber table, heap; it owns refs, out, deferreds), and each family is transparent (TrC, TrR: the family at a changed frame is the old state with the changed shared fields), so a preemption at any position leaves the fiber at a position of the same chain. Tactic fsym_run (Proofs/Phase8/FamSymRun.lean, import Lean): proves the chain by the msym_run symbolic run and each transparency fact by definitional unfolding; at an allocation (ioCont, deferredReg) the chain is cut and the next part takes the cell index or the handle as a free parameter with the precondition H.conts[c]? = some cell (fsym_state_c, fsym_state_h, fsym_state_pre). Proofs/Phase8/QueueFam.lean (heavy): all 11 non-blocking child ops (any AbstractQueue kind, free cap, free contents), take on empty (takeA_F, takeB_F, takeC_F) and offer on a full bounded queue (offerA_F, offerB_F, offerC_F) to the suspended state, and the root join protocol jp1 to jp8 over the root frame (jpA_F, jpB_F with the join callback on the child entry, jpC_F). Review batch 28 N5: ConcAny needs 1 <= cap for boundedConc (ConcKeep), so the cap 0 path is outside this row. Still missing: (1) the Synchronous ops and cede, the child start and end, the root done-during-join paths, the drain loop and the root start as family chains (the MChain segments of Q2/Q3 exist; each needs its frame form); (2) the coupling invariant: idle = root view and child view over one world, with ready.Nodup, ready entries = the fibers at a ready position, a join-protocol state (not registered / registered with cell ci and handle hd) that links the child done step to the root position, and the spec bookkeeping events(out) ++ (specRun r q rest).1 = (specRun r [] s).1 with the queue state equal to the spec contents; (3) the MultiFiber.Spec instance (run, idle, init, step, preempt, resume, done, blocked) from (1) and (2), then concSeqSpec_proven. Open. Notes: raw/project-decisions/2026-12-15-phase8-track-q4-notes.md. Batch 8.10, track Q5: gap item (1) done: all remaining segments in frame form (Proofs/Phase8/QueueFam2.lean, heavy): cede, the Synchronous ops (blocking offer and take cut at the two allocations), the three end-of-script steps (no callback, join cell initial, root waiting), the root while the child is live (j0 to jp1, jp3 to jp4, jp4 to jp5, jp5 to jp7, jp7 to jp8), the root after the child is done (done-during-join from j0 and jp4, cell result at jp7, jn to cn, cn to drain, drain turns), the root start of each kind (its 4th step forks the child and lands at j0), run() of the new child and of the woken root at any frame; tactic fsym_step. The root reads the child only at j0 (outcome), jp4 (joinReg) and jp7 (contGet), and every root chain starts there or has no precondition, so no precondition breaks in the middle of a chain (review 29 N7). Reusable parts of gap item (2): Proofs/Phase8/FamFrame.lean (heavy: shared fields of a transparent family are the frame; run() of a paused entry at a later world is the same family at the new frame) and Proofs/Phase8/QueueSpecSteps.lean (light: spec bookkeeping BK, bk_step, bk_block, bk_end). Not done: the child and root chain sets with their next-position lemmas, the run/idle predicates (design: child new/at a family/ceded/blocked/done, root before fork/live/waiting/woken/after done/done, join protocol pre/cell/reg/wait/res/post; cells are owned by fiber field, so HasCell c and the root cell survive the other fiber) and the MultiFiber.Spec instance. Open. Notes: raw/project-decisions/2026-12-15-phase8-track-q5-notes.md. Batch 8.11, track Q6: PROVEN for all ConcAny kinds, all scripts and all PChoice schedules (Proofs/Phase8/QueueConcSpec.lean, concSeqSpec_proven; axioms propext, Classical.choice, Quot.sound). Method: one generic coupling proof (Proofs/Phase8/QueueConcCore.lean, outcomes_of_child) builds the MultiFiber.Spec instance for start-one-child-then-join from a child interface ChildI (state value per contents, Ok invariant, the child families with ranks and their classification, the drain steps); Proofs/Phase8/QueueConcChild.lean builds a ChildI from a dispatcher (each op: a non-blocking chain with its specOp step, or a blocking chain A/B/C cut at the two allocations ending in a suspended state); QueueConcSpec gives the dispatchers of the abstract kinds (bounded, dropping, circular with free cap >= 1, unbounded = bounded intMax) and of Synchronous (state always empty). Root chains with TrA0/TrD and MStep facts: Proofs/Phase8/QueueFam3.lean. Real library (spikes/queue-conc-seq, 9 kinds, all 1555 scripts of length <= 4 over offer/tryOffer/take/tryTake/size/cede): FIFO 13995/13995, TestControl (2 seeds) 27990/27990, default runtime 13995/13995 on v3.7.1; the same on series/3.x 3.7.1-89-de84c01. Heavy registry: the modules import Lean (fsym tactics). Notes: raw/project-decisions/2026-12-15-phase8-track-q6-notes.md." },
  { id := "std.Dispatcher.canceledFutureFails"
    rows := ["std.Dispatcher.unsafeToFutureCancelable", "std.Dispatcher.parallel#2", "std.Dispatcher.Worker.run", "std.Dispatcher.Executor.parallel"]
    prop := ``Props.Phase8.DispatcherFuture.dispCanceledFutureFails
    status := .refuted
    thm := `CatsEffectInLean.Proofs.Phase8.DispatcherFuture.dispCanceledFutureFails_refuted
    bug := some "bugs/CE-0147.yaml"
    note := "Phase 8 batch 8.12, track N7. Statement: cancel input of the Phase 7 harness (cancelInp, \
      statement 8 inputs: each task is started, then canceled with the cancel action of \
      unsafeToFutureCancelable, and the body waits for the cancel future); on every done run, the \
      result future of each canceled task is completed with a failure. Sources: (a) the IO twin \
      IO#unsafeToFutureCancelable (IO.scala:1092-1102) fails the future with CancellationException; \
      (b) no-hang invariant: a future that never completes hangs every caller that awaits it. \
      Refuted (CE-0147): parallel(await = true), FIFO schedule (run R29, 389 micro-steps, kernel in \
      chunks): the root is done Succeeded, status 3 (canceled), the result promise stays pending \
      (promisory has no onCancel, DP:317-319). Real library: reproducers/CE-0147 (v3.7.1, series/3.x, \
      series/3.7.x). Fixed twin 33 (promisory with onCancel that fails the promise with \
      cancelExErr): the future fails (twin33_future_failed, R35, 393 steps). Wrong functions: 5 (the cancel \
      action raises) and 7 (it drops the request): the task ends and completes the future with success (canceledFuture_v5 R30, canceledFuture_v7 R31). Heavy \
      (decision 55: Dispatcher runs need about 6.7 GB per chunk)." },
  { id := "std.Dequeue.zeroCapacityFifo"
    rows := ["std.Dequeue.bounded", "std.Dequeue.BoundedDequeue.offerBack", "std.Dequeue.BoundedDequeue.takeFront", "std.DequeueSink.offer", "std.DequeueSource.take"]
    prop := ``Props.Phase8.DequeueZeroFifo.dqZeroFifo
    status := .refuted
    thm := `CatsEffectInLean.Proofs.Phase8.DequeueZeroFifo.dqZeroFifo_refuted
    bug := some "bugs/CE-0148.yaml"
    note := "Phase 8 batch 8.13, track N8 (eighth search round, twin). Statement: the CE test \
      'respect fifo order with zero capacity' of the bounded Queue tests (QueueSuite.scala:155-167; \
      commit 78138221d1, PR 3194) on Dequeue.bounded(0) (Dequeue extends Queue, D:27; bounded(0) \
      allowed, D:71-73): k offerers start, offerer i sleeps i then offers i, the root sleeps 2k and \
      takes k times; for every k, fuel and PChoice schedule a successful root returns [0, ..., k-1]. \
      Harness Props/Phase8/DequeueZeroFifo.lean (namespace 164, targets of the track D harness). \
      Refuted by one kernel run (k = 4, default schedule: [0, 1, 3, 2]): a take that finds an element \
      and a waiting offerer releases the next offerer (D:208-212); that offerer finds no taker and no \
      room (D:163) and goes to the end of the offerer queue (D:180). Twin runs: Queue.synchronous and \
      Queue.bounded(0) give [0, 1, 2, 3, 4] (qSync_run, qBounded0_run). PQueue.bounded(0) has the \
      same code shape and the same model result, but a PQueue promises priority order, not FIFO, so \
      it is not in the statement. Real library (spikes/n8-probe2, TestControl): Dequeue.bounded(0) \
      [0, 1, 3, 2, 4] and [0, 2, 4, 3, 1] (random TestControl seeds); Queue.synchronous [0, 1, 2, 3, 4]. \
      Heavy (kernel runs, 31 s). Track N9 (review 33 N3): the reproducer also runs k = 4 (16/20 \
      TestControl, 19/20 default-runtime runs not FIFO on v3.7.1) and shows k = 3 breaks too (11/20, \
      6/20), k = 2 never; fixed twin variant 71 (Std/DequeueFixedZero.lean, the check of \
      Queue.scala:441 added to D:208-212) keeps the order on k = 4 and k = 5 \
      (Proofs/Phase8/DequeueZeroFifoFixed.lean: fixed4_run, fixed5_run)." },
  { id := "std.Queue.twinSeq.ordinary"
    rows := ["std.Queue.bounded", "std.Queue.dropping", "std.Queue.unbounded", "std.Queue.AbstractQueue.offer", "std.Queue.AbstractQueue.tryOffer", "std.Queue.AbstractQueue.take", "std.Queue.AbstractQueue.tryTake", "std.Queue.AbstractQueue.size", "std.Queue.BaseBoundedAsyncQueue.take", "std.Queue.BaseBoundedAsyncQueue.tryTake", "std.Queue.BaseBoundedAsyncQueue.size", "std.Queue.BoundedAsyncQueue.offer", "std.Queue.BoundedAsyncQueue.tryOffer", "std.Queue.BoundedAsyncQueue.unsafeTryOffer", "std.Queue.DroppingAsyncQueue.offer", "std.Queue.DroppingAsyncQueue.tryOffer", "std.Queue.UnboundedAsyncQueue.offer", "std.Queue.UnboundedAsyncQueue.unsafeOffer", "std.Queue.UnboundedAsyncQueue.tryOffer", "std.Queue.UnboundedAsyncQueue.take", "std.Queue.UnboundedAsyncQueue.tryTake", "std.Queue.UnboundedAsyncQueue.size"]
    prop := ``Props.Phase7.Queue.twinSeqOrdinary
    status := .proven
    thm := `CatsEffectInLean.Proofs.Phase8.QueueTwinSeqOrdinary.twinSeqOrdinary_proven
    note := "Statement 6 (std.Queue.twinSeq) for ordinary scripts (review batch 33 N1, AGENTS.md section 6, \
      decision 99): for 2 <= cap < 65534, the pairs (boundedForConcurrent(cap), bounded(cap)), \
      (droppingForConcurrent(cap), dropping(cap)), (unboundedForConcurrent, unbounded) and every script \
      with at most intMax adds (offer, tryOffer), each run of one side (all schedules) has a run of the \
      other side with the same summary and the same trace, in both directions. Bound: twinSeq is false in \
      the model only through the capacity Int.MaxValue of unboundedForConcurrent (Queue.scala:101-103 \
      vs :105-106); a BoundedQueue refuses an add only when size < capacity fails (offer :405, tryOffer \
      :422), and the size before an add is at most the number of earlier adds. intMax + 1 adds is the \
      input of QueueTwinSeq.twinSeq_false_model, so the bound is exact. PROVEN (batch 8.14, track Q9; \
      Proofs/Phase8/QueueTwinSeqOrdinary.lean, heavy; axioms propext, Classical.choice, Quot.sound): \
      every run of a side meets QQ (concQQ, asyncQQ: the Q6/Q7 coupling proofs), the other side has a \
      halting run with QQ (concProgress, asyncProgress, track Q8), both sides have the same specRun \
      (same rule; block intMax = unbounded for at most intMax adds: specRun_block_eq_unbounded), and \
      QQ now fixes the trace itself: the Q6/Q7 bookkeeping reads the trace with evs (every value \
      decoded, a non-event value gets tag 8, which no spec event has) instead of events, so evs out = \
      specRun gives out (evs_inj) and still events out = specRun (events_of_evs, qq_seq). Real library \
      (spikes/queue-twin-seq/QueueTwinSeqOrdinaryCheck.scala: 1555 exhaustive scripts of length <= 4, \
      3000 random of length 5..12, 40 with 10..2000 adds; caps 2, 3, 4, 65533 and the unbounded pair; \
      41355 pairs): FIFO, TestControl (3 seeds) and default runtime agree on v3.7.1 and on series/3.x \
      3.7.1-89-de84c01. Notes: \
      raw/project-decisions/2026-12-16-phase8-track-q9-notes.md." },
  { id := "std.Queue.twinSeq.finite"
    rows := ["std.Queue.bounded", "std.Queue.dropping", "std.Queue.AbstractQueue.offer", "std.Queue.AbstractQueue.tryOffer", "std.Queue.AbstractQueue.take", "std.Queue.AbstractQueue.tryTake", "std.Queue.AbstractQueue.size", "std.Queue.BaseBoundedAsyncQueue.take", "std.Queue.BaseBoundedAsyncQueue.tryTake", "std.Queue.BaseBoundedAsyncQueue.size", "std.Queue.BoundedAsyncQueue.offer", "std.Queue.BoundedAsyncQueue.tryOffer", "std.Queue.BoundedAsyncQueue.unsafeTryOffer", "std.Queue.DroppingAsyncQueue.offer", "std.Queue.DroppingAsyncQueue.tryOffer"]
    prop := ``Props.Phase7.Queue.twinSeqFinite
    status := .proven
    thm := `CatsEffectInLean.Proofs.Phase8.QueueTwinSeqFinite.twinSeqFinite_proven
    note := "Statement 6 (std.Queue.twinSeq) for the two finite-capacity pairs, with no bound on the number \
      of adds (review batch 34 N1, decision 101): for 2 <= cap < 65534, the pairs \
      (boundedForConcurrent(cap), bounded(cap)) and (droppingForConcurrent(cap), dropping(cap)) \
      (Queue.scala:74-91, :93-99, :108-115, :196-210) and every script, each run of one side (all \
      schedules) has a run of the other side with the same summary and the same trace, in both \
      directions. Both sides of a pair refuse (bounded) or drop (dropping) an add at the same capacity, \
      so the intMax bound of std.Queue.twinSeq.ordinary is needed only for the unbounded pair. PROVEN \
      (batch 8.15, track Q10; Proofs/Phase8/QueueTwinSeqFinite.lean, heavy; axioms propext, \
      Classical.choice, Quot.sound): the first two cases of twinSeqOrdinary_proven, which never used \
      the bound (sameResults_of with concQQ/asyncQQ, concProgress/asyncProgress, equal specs by equal \
      rules). Real library (spikes/queue-twin-seq/QueueTwinSeqFiniteCheck.scala: 1555 exhaustive \
      scripts of length <= 4, 3000 random of length 5..12, 40 with 10..2000 ops, 4 random scripts of \
      200000 ops (about 100000 adds each), 2 alternating scripts with 100000 adds each; caps 2, 3, 4, 7, \
      100, 65533; 55212 pairs): FIFO, TestControl (3 seeds) and default runtime agree on v3.7.1 and on \
      series/3.x 3.7.1-89-de84c01 (Queue.scala unchanged up to series/3.x afba151). Notes: \
      raw/project-decisions/2026-12-16-phase8-track-q10-notes.md." },
  { id := "std.Hotswap.swapReturnsOwn"
    rows := ["std.Hotswap.create", "std.Hotswap.apply", "std.Hotswap.swap", "std.Hotswap.clear", "std.NonEmptyHotswap.swap", "std.NonEmptyHotswap.empty"]
    prop := ``Props.Phase8.HotswapSwapOwn.hsSwapOwn
    status := .refuted
    thm := `CatsEffectInLean.Proofs.Phase8.HotswapSwapOwn.hsSwapOwn_refuted
    bug := some "bugs/CE-0149.yaml"
    note := "Phase 8 batch 8.14, track N9 (ninth search round; twin: the same method in v3.6.x and \
      its Scaladoc). Statement: Hotswap#swap returns the R that it allocated (HS:57-58 'returns the \
      newly allocated R'). Harness of track H (Props/Phase7/Hotswap.lean): kinds 2 (Hotswap.create) \
      and 3 (Hotswap.apply), fiber scripts of swap j, get, getOpt, clear, each op as op.attempt with \
      a logged result; all user programs pure, no cancels, no late ops (test-program shapes, each \
      reason in the Props header); for all fuel and PChoice schedules: a stopped run is \
      Succeeded(()) and the n-th result of fiber t for swap j is Right(i) with instance i of \
      resource j. Refuted by one kernel run (own_ref: kind 2, fibers [swap 1] and [swap 2], \
      schedule pick 0 x 109 then preempt): fiber 0 allocated instance 0 (resource 1) and its swap \
      returns instance 1 (resource 2). Cause: since 3.7.0 swap is nes.swap(next.map(_.some)) *> \
      get.use(_.get.pure[F]) (HS:109-113): two lock sections; in v3.6.4 swap returned its own r \
      (HS:136 at v3.6.4). Second shape (hsSwapOwn_refuted_clear, own_clr): a concurrent clear makes \
      swap raise NoSuchElementException. Witness: FIFO run own_w meets the conclusion (swapOwn_sat). \
      Wrong function: variant 7 (swap drops) breaks it (swapOwn_v7). Real library: \
      reproducers/CE-0149 (default runtime, 200 rounds): v3.7.1 181/200 and 93/200; series/3.x and \
      series/3.7.x reproduce; v3.6.4 0/200 and 0/200. Heavy (kernel runs in chunks, about 6 GB). \
      Fixed twin (track N10, review 34 N3): variant 51 (Std/HotswapFixedSwap.lean, the one-lock swap \
      of v3.6.4 on the Option state) meets the conclusion on the inputs and schedules of own_ref and \
      own_clr (Proofs/Phase8/HotswapSwapOwnFixed.lean: fix_ref_own, fix_clr_own; kernel runs \
      R_fix_ref, R_fix_clr); evidence for the cause, not a proof of the statement for variant 51." },
  { id := "std.Queue.Async.seqSpec"
    rows := ["std.Queue.bounded", "std.Queue.dropping", "std.Queue.unbounded", "std.Queue.BaseBoundedAsyncQueue.take", "std.Queue.BaseBoundedAsyncQueue.tryTake", "std.Queue.BaseBoundedAsyncQueue.size", "std.Queue.BoundedAsyncQueue.offer", "std.Queue.BoundedAsyncQueue.tryOffer", "std.Queue.BoundedAsyncQueue.unsafeTryOffer", "std.Queue.DroppingAsyncQueue.offer", "std.Queue.DroppingAsyncQueue.tryOffer", "std.Queue.UnboundedAsyncQueue.offer", "std.Queue.UnboundedAsyncQueue.unsafeOffer", "std.Queue.UnboundedAsyncQueue.tryOffer", "std.Queue.UnboundedAsyncQueue.take", "std.Queue.UnboundedAsyncQueue.tryTake", "std.Queue.UnboundedAsyncQueue.size"]
    prop := ``Props.Phase7.Queue.asyncSeqSpec
    status := .proven
    thm := `CatsEffectInLean.Proofs.Phase8.QueueAsyncSpec.asyncSeqSpec_proven
    note := "Sequential specification (decision 63, review batch 12): one fiber runs any script of \
      offer/tryOffer/take/tryTake/size/cede, the root joins it, cancels it and drains; the trace and the \
      summary equal specRun, a FIFO queue with the factory's capacity rule (block, drop, circular, \
      unbounded, synchronous). All schedules. Checks every public operation, so an operation that raises, \
      hangs, drops or doubles its effect breaks it. All Async kinds, under sequential consistency. Satisfiable \
      (QueueWitness.seqSpec_satisfiable). Battery: QueueBatteryAsync (BoundedAsyncQueue, 18 rows). Smoke: \
      qsmoke (every kind). Status: PROVEN (batch 8.12, track Q7; last paragraph). History before batch 8.12 (the Open sentences are superseded): Phase 8 batch 8.4, track P3: not proven. The P2/P3 method (SingleFiber.halts_of_good, outcomes_of_good and sym_run segments) does not apply: the harness runs the script in a child fiber that the root starts and joins (runs k [s] [] (.join [0])), so two fibers are live and a PChoice can preempt either one. Missing lemma: a two-fiber schedule lemma for start-one-child-then-join (every PChoice run of the root's start and join around the child's script halts with the observation of the run where the child runs alone, then the root's join completes). Further missing: the ring-buffer invariant of BoundedAsyncQueue/UnboundedAsyncQueue (head and tail counters, slot array) related to the spec's FIFO list, with the index arithmetic modulo the capacity for any cap < asyncLimit. Batch 8.5, track P4: the generic schedule lemma now exists: Proofs/Phase8/MultiFiber.lean, outcomes_of_spec (any number of fibers; obligations on one step, one resume of a ready task, one preemption, the start state and the halt; SingleFiber.outcomes_of_good is a special case: outcomes_of_good_via_spec). Still missing for this row: a MultiFiber.Spec instance for the start-one-child-then-join harness (run and idle predicates for the product of the root's join-protocol states and the child's script families, with a frame for the shared heap fields conts, handles, trace and ready, and the join callback of the child's done), and sym_run support for two-fiber families (MStep, goodRes_of_mStep). Batch 8.6, track Q: root side of the start-then-join protocol proven for any frame (any root resume tag, idle fiber entry, child entry, heap; Proofs/Phase8/JoinRoot.lean, heavy): j0_to_j8 (child not done: 8 MSteps from joinNext to the suspended contGet; one new cont cell in state waiting, one new handle, the join callback (handles, join s) on the child), rootWoken_resume (run() of the root after the join callback woke it: joined event, then joinNext on the empty join list), j0_done (child done before the join: joined at once), jn_to_cn (done child: cancelAllIO reaches the empty cancel list; then the kind-specific drain). Tools: Proofs/Phase8/MChain.lean (chains of MStep), Proofs/Phase8/MSymRun.lean (msym_run: MStep chains with a free frame; msym_eq: one equation, for example a resume). Still missing: the child side (the script run of each kind as MStep chains with a free frame for conts, handles and ready; a blocking take or offer adds a cont cell and a handle), the coupling invariant and the MultiFiber.Spec instance, and decoder copies with equality proofs for a free capacity (Obj.ofId?, famOf decode the object id). Open. Track Q continuation: child offer on boundedConc 1 runs by msym_run with a free frame (9 MSteps, stops at the script tail); with a free capacity the symbolic run does not finish (33 GB after 6 min): the object id with a free cap blocks Obj.ofId? / famOf. Blocker: an abstract queue-object decoder in the symbolic run (like decM / decB in SymRun.Ctx) with an equality proof for the real decoder. Notes: raw/project-decisions/2026-12-15-phase8-track-q-continuation-notes.md. Batch 8.7, track Q2: the free-capacity blocker is solved for the Concurrent objects (free object id with decoder equations, Proofs/Phase8/QueueDec.lean; child segments in Proofs/Phase8/QueueChild.lean, see std.Queue.Concurrent.seqSpec). The Async objects (QueueAsync.Obj.ofId?) need the same decoder equations and their own segments (ring buffer). Open. Notes: raw/project-decisions/2026-12-15-phase8-track-q2-notes.md. Batch 8.9, track Q4: not attempted; the Concurrent row is not closed yet. The family-chain tools (FamChain, FamSymRun) apply to the Async objects too once their decoder equations exist. Open. Batch 8.11, track Q6: the Concurrent row is proven (Proofs/Phase8/QueueConcSpec.lean). The coupling proof QueueConcCore.outcomes_of_child is generic in the child interface ChildI, but its state value, decoder (Obj.ofId?) and op chains are the Concurrent ones; the Async side needs its own decoder equations, op chains (ring buffer) and a ChildI. Open. Batch 8.12, track Q7: PROVEN for all AsyncAny kinds (bounded and dropping with 1 < cap < asyncLimit, unbounded), all scripts and all PChoice schedules (Proofs/Phase8/QueueAsyncSpec.lean, asyncSeqSpec_proven; axioms propext, Classical.choice, Quot.sound). Method: the generic coupling proof of track Q6 (QueueConcCore.outcomes_of_child), now with the queue cells as a list (Proofs/Phase8/QueueFamL.lean: the child owns all its Ref cells), and a third op form in the dispatcher (QueueConcChild.Blk1D: an op that blocks with one allocation, the IOCont cell, no Deferred and no handle). Decoder equations: Proofs/Phase8/QueueDecA.lean (light; decA_bObjId, decU_uObjId). Op, drain and root chains: Proofs/Phase8/QueueAsyncFam.lean. No ring-buffer invariant is necessary: the model of the Async buffers is a list under sequential consistency (Std/QueueAsync.lean, decision 59), so the proof is about the sequentially consistent subset of the JVM runs. Real library (spikes/queue-async-seq: bounded 2, 3, 4, 65533, dropping 2, 3, unbounded; all 1555 scripts of length <= 4 over offer/tryOffer/take/tryTake/size/cede): FIFO 10885/10885, TestControl (2 seeds) 21770/21770, default runtime 10885/10885 on v3.7.1; the same on series/3.x 3.7.1-89-de84c01. Heavy registry: the modules import Lean (fsym tactics). Notes: raw/project-decisions/2026-12-16-phase8-track-q7-notes.md." }
]

end CatsEffectInLean
