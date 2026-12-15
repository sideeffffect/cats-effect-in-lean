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
  `CatsEffectInLean.Proofs.Phase8.QueueConcSpec]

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
      meet the statement on v3.7.1 and series/3.x 3.7.1-89-de84c01. Heavy registry (track K, review batch 23 C4): the tactic module imports Lean, and in the default target the whole Lean library entered the lake check --paranoid export (nanoda over 20 GB)." }
]

end CatsEffectInLean
