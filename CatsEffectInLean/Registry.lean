import CatsEffectInLean.Props.IO.MonadCancelLaws
import CatsEffectInLean.Proofs.IO.MonadCancelLaws
import CatsEffectInLean.Props.Calibration.SyncStep
import CatsEffectInLean.Proofs.Calibration.SyncStep
import CatsEffectInLean.Props.Calibration.ResourceEval
import CatsEffectInLean.Proofs.Calibration.ResourceEval
import CatsEffectInLean.Props.Calibration.QueueTimeout
import CatsEffectInLean.Proofs.Calibration.QueueTimeout
import CatsEffectInLean.Props.Calibration.FatalRaise
import CatsEffectInLean.Proofs.Calibration.FatalRaise
import CatsEffectInLean.Props.Phase6.Race
import CatsEffectInLean.Props.Phase6.Bracket
import CatsEffectInLean.Proofs.Phase6.BracketFullTwin
import CatsEffectInLean.Props.Phase6.Memoize
import CatsEffectInLean.Proofs.Phase6.MemoizeStuck
import CatsEffectInLean.Props.Phase6.Resource
import CatsEffectInLean.Proofs.Phase6.ResourceBoth
import CatsEffectInLean.Props.Phase6.ParTraverse
import CatsEffectInLean.Props.Phase7.Queue
import CatsEffectInLean.Props.Phase7.Semaphore
import CatsEffectInLean.Proofs.Phase7.SemaphoreCount
import CatsEffectInLean.Props.Phase7.CountDownLatch
import CatsEffectInLean.Props.Phase7.CyclicBarrier
import CatsEffectInLean.Props.Phase7.Supervisor
import CatsEffectInLean.Props.Phase7.Dispatcher
import CatsEffectInLean.Props.Phase7.AtomicCell
import CatsEffectInLean.Props.Phase7.Hotswap
import CatsEffectInLean.Props.Phase7.Dequeue
import CatsEffectInLean.Proofs.Phase7.DequeueFrontN
import CatsEffectInLean.Proofs.Phase7.DequeueTakeN
import CatsEffectInLean.Props.Phase7.MapRef
import CatsEffectInLean.Proofs.Phase7.MapRefAccess
import CatsEffectInLean.Proofs.Phase8.PollInFinalizer
import CatsEffectInLean.Props.Phase8.RacePairReport
import CatsEffectInLean.Props.Phase8.PollInFinalizer
import CatsEffectInLean.Props.Phase8.ParTraverseFinalizers
import CatsEffectInLean.Proofs.Phase8.ParTraverseFinalizers
import CatsEffectInLean.Props.Phase8.GuaranteeCaseBracket
import CatsEffectInLean.Props.Phase8.GuaranteeBracket
import CatsEffectInLean.Props.Phase8.DeferredOnce
import CatsEffectInLean.Proofs.Phase8.DeferredOnce
import CatsEffectInLean.Proofs.Phase8.GuaranteeBracketWitness
import CatsEffectInLean.Props.Phase8.TimeoutUncancelable
import CatsEffectInLean.Proofs.Phase8.TimeoutUncancelable
import CatsEffectInLean.Props.Phase8.IOLocalThrow
import CatsEffectInLean.Proofs.Phase8.IOLocalThrow
import CatsEffectInLean.Props.Phase8.ResourceThrow
import CatsEffectInLean.Proofs.Phase8.ResourceThrow
import CatsEffectInLean.Props.Phase8.ResourceGuaranteeCase
import CatsEffectInLean.Proofs.Phase8.ResourceGuaranteeCase

/-!
# Property registry

One `Entry` for each registered property. The audit (`lake exe audit`, see
`tools/Audit/Core.lean` and `wiki/methodology/registry-and-audit.md`) checks
each entry mechanically:

- `prop` is a definition of type `Prop` in a `CatsEffectInLean.Props.*` module;
- for `proven`, the type of `thm` is exactly `prop` (the constant, not its unfolding);
- for `refuted`, the type of `thm` is exactly `¬ prop`, and `bug` names an existing file;
- `prop` and `thm` use only the axioms `propext`, `Classical.choice`, `Quot.sound`;
- each row in `rows` is an id in `inventory/inventory.csv`, and each `modelled`
  row there names an entry that lists it;
- a `modelled` row names at least one `proven` or `refuted` entry (decision 28). An
  `open` entry lists its rows, but they stay `todo`.

Write names with double backticks (``` ``CatsEffectInLean.Props.foo ```).
Lean then rejects a name that does not exist when this file compiles.
Import the `Props` and `Proofs` modules that the entries name.
-/

namespace CatsEffectInLean

/-- Settlement status of a registered property. -/
inductive Status where
  /-- Stated, not yet proven or refuted. `thm` must be `none`. -/
  | «open»
  /-- `thm : prop`. -/
  | proven
  /-- `thm : ¬ prop`, with a bug record. -/
  | refuted
  deriving Repr, DecidableEq, Inhabited

/-- One registered property. -/
structure Entry where
  /-- Unique id, for example `kernel.MonadCancel.uncancelable.pollIsIdentity`. -/
  id : String
  /-- Inventory row ids (column `id` of `inventory/inventory.csv`) that this entry covers. -/
  rows : List String
  /-- Name of the property definition (`def foo : Prop := ...`). -/
  prop : Lean.Name
  status : Status
  /-- Name of the theorem. Required for `proven` and `refuted`; `none` for `open`. -/
  thm : Option Lean.Name := none
  /-- Path of the bug record (`bugs/<id>.yaml`) from the repository root. Required for `refuted`. -/
  bug : Option String := none
  /-- Free text, for example why an `open` entry is hard. -/
  note : String := ""
  deriving Repr, Inhabited

/-- The registry. One entry per (law, instance) (decision 16). -/
def registry : List Entry := [
  { id := "laws.MonadCancelLaws.canceledAssociatesLeftOverFlatMap.IO"
    rows := ["laws.MonadCancelLaws.canceledAssociatesLeftOverFlatMap"]
    prop := ``Props.IO.MonadCancelLaws.canceledAssociatesLeftOverFlatMap
    status := .proven
    thm := ``Proofs.IO.MonadCancelLaws.canceledAssociatesLeftOverFlatMap_proven
    note := "IO, EqvP (all schedules, preemption at any run-loop iteration); fa never runs \
      (both sides: Canceled, empty trace; state families of 13 and 8 states)" },
  { id := "laws.MonadCancelLaws.forceRCanceledShortCircuits.IO"
    rows := ["laws.MonadCancelLaws.forceRCanceledShortCircuits"]
    prop := ``Props.IO.MonadCancelLaws.forceRCanceledShortCircuits
    status := .proven
    thm := ``Proofs.IO.MonadCancelLaws.forceRCanceledShortCircuits_proven
    note := "IO, EqvP; forceR = handleError(_ => ()).productR (IO.scala:452-454); fa never runs \
      (state family of 19 states)" },
  { id := "laws.MonadCancelLaws.onCancelAssociatesOverUncancelableBoundary.IO"
    rows := ["laws.MonadCancelLaws.onCancelAssociatesOverUncancelableBoundary"]
    prop := ``Props.IO.MonadCancelLaws.onCancelAssociatesOverUncancelableBoundary
    status := .«open»
    note := "Believed true: the NB comment (L/MonadCancelLaws.scala:47-60) is about the monad laws, \
      not this law. Bounded smoke tests (11 fa, picks and outside cancels) agree. Proof needs a \
      simulation: the two states differ only in the order of OnCancelK and UncancelableK, which \
      the succeeded/failed chain pops with no run-loop iteration in between." },
  { id := "laws.MonadCancelLaws.uncancelablePollIsIdentity.IO"
    rows := ["laws.MonadCancelLaws.uncancelablePollIsIdentity"]
    prop := ``Props.IO.MonadCancelLaws.uncancelablePollIsIdentity
    status := .«open»
    note := "Open, statement now with EqvP (decision 36). The replay-Eqv difference for \
      fa = start(emit 9) >> emit 1 >> n flatMaps >> emit 2 (n = 509 at default thresholds) is gone: \
      the right side reaches trace [1, 9, 2] with one preemption (EnumPExamples.default_rhs_preempt); \
      with thresholds 2/4 the exact EqvP sets agree for n = 0..9 (kernel: n = 0..3). A proof for all \
      fa needs a simulation between the runs (extra Uncancelable/UnmaskRunLoop pair); not done." },
  { id := "core.IO.syncStep.syncStepIdentitySyncIO"
    rows := ["core.IO.syncStep#2", "core.IO.IOAsync.syncStep", "core.SyncStep.MaxSteps",
      "core.SyncStep.interpret#2", "core.SyncIO.unsafeRunSync"]
    prop := ``Props.Calibration.syncStepIdentitySyncIO
    status := .refuted
    thm := some ``Proofs.Calibration.syncStepIdentitySyncIO_refuted
    bug := some "bugs/CE-0001.yaml"
    note := "AsyncLaws.syncStepIdentity for IO#syncStep with G = SyncIO, single-fiber driver, \
      step-only schedules (no external cancel, decision 26), WellFormed fa/env with opaque polls \
      (decision 37), non-fatal errors only (NonFatalOnly, decision 38; fatal errors are CE-0004), \
      observations up to Poll identity (eraseObs); counterexample = \
      case 4 of reproducers/CE-0001 (IO.uncancelable(_ => IO.canceled *> flag.set(true))). \
      Rows: only those the witness exercises; the SyncIO run-loop rows went back to todo. \
      Fixed twin (decision 39): Model/SyncStepFixed.lean mirrors upstream PR #4700; it satisfies \
      the statement on 10 bounded programs (Proofs.Calibration.SyncStepTwin.fixed_twin), v3.7.1 \
      fails 5 of them (v371_fails)." },
  { id := "kernel.Resource.eval.preservesUncancelable"
    rows := ["kernel.Resource.eval", "kernel.Resource.allocatedCase", "kernel.Resource.pure"]
    prop := ``Props.Calibration.resourceEvalPreservesUncancelable
    status := .refuted
    thm := some ``Proofs.Calibration.resourceEvalPreservesUncancelable_refuted
    bug := some "bugs/CE-0002.yaml"
    note := "Scaladoc Resource.scala:986-987 'Preserves interruptibility of fa': for \
      fa = IO.uncancelable(_ => g), Resource.eval(fa).allocatedCase <-> \
      IO.uncancelable(_ => Resource.eval(fa).allocatedCase) (EqvP: all schedules with a \
      preemption at any run-loop iteration, F = IO). Counterexample g = IO.canceled: exact \
      outcome sets {Canceled} vs {Succeeded} = case C of reproducers/CE-0002. Fixed twin \
      (PR #4630, allocatedCaseFixed) satisfies the equation for a family of g, also with \
      child fibers (decision 39)." },
  { id := "std.Queue.UnboundedAsyncQueue.take.timeout.noLostElement"
    rows := ["std.Queue.unbounded", "std.Queue.UnboundedAsyncQueue.unsafeOffer",
      "std.Queue.UnboundedAsyncQueue.offer", "std.Queue.UnboundedAsyncQueue.take",
      "std.Queue.UnboundedAsyncQueue.tryTake", "std.UnsafeUnbounded.put",
      "std.UnsafeUnbounded.take", "std.UnsafeUnbounded.Cell.apply",
      "core.IO.timeout", "core.IO.racePair",
      "core.IOFiber.runLoop.RacePair", "core.IO.asyncCheckAttempt"]
    prop := ``Props.Calibration.QueueTimeout.takeTimeoutNoLostElement
    status := .refuted
    thm := some ``Proofs.Calibration.QueueTimeout.takeTimeoutNoLostElement_refuted
    bug := some "bugs/CE-0003.yaml"
    note := "No lost element for program A of reproducers/CE-0003 (offer xs; take.timeout(d) in a \
      started fiber; cancel it; join; drain), all xs, d, s and pick schedules. Counterexample: \
      xs = [42], d = 1000, s = 1, FIFO schedule: the take racer completes Succeeded(42) after \
      the consumer is canceled; the racePair finalizer drops the outcome. Row core.IO.timeoutTo \
      is not listed: this property uses only IO#timeout (TimeoutException fallback). Since \
      Phase 6 track D, Model/Timeout.lean mirrors timeoutTo with any fallback (timeoutToIO), \
      but no settled entry names core.IO.timeoutTo yet, so the row stays todo." },
  { id := "core.SyncIO.runLoop.Error.fatalTwin"
    rows := ["core.IOFiber.runLoop.Error", "core.SyncIO.runLoop.Error"]
    prop := ``Props.Calibration.raiseErrorTwin
    status := .refuted
    thm := some ``Proofs.Calibration.FatalRaise.raiseErrorTwin_refuted
    bug := some "bugs/CE-0004.yaml"
    note := "For every error e, IO.raiseError(e).handleErrorWith(_ => IO.pure(1)) (limit \
      Int.MaxValue) has the same observations directly (IO run loop) and through syncStep \
      (SyncIO run loop), over all step-only schedules. Counterexample: fatal e. Direct: fatal \
      (IOFiber.scala:265-269 onFatalFailure); stepped: Succeeded(1) (SyncIO.scala:257-259 has \
      no check). Fixed twin (SyncIOEnv.fixFatalRaise) holds on the bounded domain (fixed_twin); \
      v3.7.1 holds on its non-fatal members (v371_nonFatal)." },
  { id := "core.SyncIO.runLoop.Error.fatalTwin.nonFatal"
    rows := ["core.IOFiber.runLoop.Error", "core.SyncIO.runLoop.Error"]
    prop := ``Props.Calibration.raiseErrorTwinNonFatal
    status := .«open»
    note := "Ordinary inputs of CE-0004 (AGENTS.md section 6). Proven only for the bounded \
      domain e in {nonFatal 0, interrupted 0} (Proofs.Calibration.FatalRaise.v371_nonFatal). \
      A proof for all codes needs a lemma that runs do not depend on the error code (decide \
      cannot check a free code). Search (Phase 8 batch 8.2, track G): lake exe fatalsmoke evaluates the hypotheses of StepCheck.stepIdentity_of_check that v371_nonFatal decides, per code: codes 0..99,999 and 4,294,967,000..4,294,976,999, kinds nonFatal and interrupted (220,000 errors): all hold, so the v371_nonFatal proof term works for each of them; wrong function: kind fatal (CE-0004) fails the checks for all 110,000 codes." },
  -- Phase 6, track R (race, both, raceOutcome, bothOutcome, timeout; Props/Phase6/Race.lean)
  { id := "core.IO.race.combNoLeak"
    rows := ["core.IO.race", "core.IO.race#2", "core.IO.raceOutcome", "core.IO.both", "core.IO.both#2",
      "core.IO.bothOutcome", "core.IO.bothOutcome#2", "kernel.GenSpawn.race",
      "kernel.GenSpawn.raceOutcome", "kernel.GenSpawn.both", "kernel.GenSpawn.bothOutcome"]
    prop := ``Props.Phase6.Race.combNoLeak
    status := .«open»
    note := "No leaked fiber: for the four kernel defaults (IO dispatches to them, no own body), \
      all WellFormed sides, all user code and all PChoice schedules, when the root (the \
      combinator) completes, its racePair has no live child (Model/Leak.lean). Smoke: \
      lake exe leaksmoke (140,400 random runs, 0 violations; wrong function 'race without \
      cancel' leaks), spikes/race-leak/LeakSmoke.scala on CE 3.7.1 (7,038 completed runs, 0 \
      violations). Open: needs an invariant over Step/SchedP that a racing fiber passes its \
      combinator only after both children are done; exact search does not scale (>10^4 states). Track P (2026-11-10): not settled. Proven so far: F1/F1b/F2 frame lemmas for all runs \
      (Proofs/Lemmas/Frame.lean: owner_stable, result_stable). Gap: runtime grammar S, slot-0 \
      discipline F3, outcome stability F4 with the takeover/join protocols P1/P2, handle secrecy H, \
      and the control invariant C(r) of the racing fiber (raw/cats-effect/2026-11-10-race-invariant-track-p-notes.md). Decision 58 (review 9 R1 survey, track G): the side codes are odd references src0/src1, not \
      data numbers; user code cannot re-run fa/fb by name (RaceWitness.forged_race_sources). A \
      re-run broke no claim before (more user code; the claims are about the root's racePair)." },
  { id := "core.IO.race.combCanceledNoLeak"
    rows := ["core.IO.race", "core.IO.race#2", "core.IO.raceOutcome", "core.IO.both", "core.IO.both#2",
      "core.IO.bothOutcome", "core.IO.bothOutcome#2", "kernel.GenSpawn.race",
      "kernel.GenSpawn.raceOutcome", "kernel.GenSpawn.both", "kernel.GenSpawn.bothOutcome"]
    prop := ``Props.Phase6.Race.combCanceledNoLeak
    status := .«open»
    note := "Decision 50 form of combNoLeak: a parent starts the combinator, cancels it and joins \
      it; at root completion fiber 1 has no live race child. Same smoke evidence; open for the \
      same reason. Track P (2026-11-10): not settled. Proven so far: F1/F1b/F2 frame lemmas for all runs \
      (Proofs/Lemmas/Frame.lean: owner_stable, result_stable). Gap: runtime grammar S, slot-0 \
      discipline F3, outcome stability F4 with the takeover/join protocols P1/P2, handle secrecy H, \
      and the control invariant C(r) of the racing fiber (raw/cats-effect/2026-11-10-race-invariant-track-p-notes.md). Decision 58 (review 9 R1 survey, track G): the side codes are odd references src0/src1, not \
      data numbers; user code cannot re-run fa/fb by name (RaceWitness.forged_race_sources). A \
      re-run broke no claim before (more user code; the claims are about the root's racePair)." },
  { id := "core.IO.timeout.noLeak"
    rows := ["core.IO.timeout"]
    prop := ``Props.Phase6.Race.timeoutNoLeak
    status := .«open»
    note := "fa.timeout(d), direct and canceled by a parent (decision 50): at root completion the \
      timeout's racePair (source and sleep) has no live child. Smoke as combNoLeak; open. Track P (2026-11-10): not settled. Proven so far: F1/F1b/F2 frame lemmas for all runs \
      (Proofs/Lemmas/Frame.lean: owner_stable, result_stable). Gap: runtime grammar S, slot-0 \
      discipline F3, outcome stability F4 with the takeover/join protocols P1/P2, handle secrecy H, \
      and the control invariant C(r) of the racing fiber (raw/cats-effect/2026-11-10-race-invariant-track-p-notes.md). Decision 58 (review 9 R1 survey, track G): the side codes are odd references src0/src1, not \
      data numbers; user code cannot re-run fa/fb by name (RaceWitness.forged_race_sources). A \
      re-run broke no claim before (more user code; the claims are about the root's racePair)." },
  { id := "core.IO.raceOutcome.isWinnerOutcome"
    rows := ["core.IO.raceOutcome", "kernel.GenSpawn.raceOutcome"]
    prop := ``Props.Phase6.Race.raceOutcomeIsWinnerOutcome
    status := .«open»
    note := "raceOutcome returns Left(oc) only if fiber 1 (fa) ended with oc, Right(oc) only if \
      fiber 2 (fb) did. Smoke: leaksmoke (0 violations). Open: same invariant argument (needs H, \
      F4 and the first-write rule of the race ContState). Track P (2026-11-10): not settled. Proven so far: F1/F1b/F2 frame lemmas for all runs \
      (Proofs/Lemmas/Frame.lean: owner_stable, result_stable). Gap: runtime grammar S, slot-0 \
      discipline F3, outcome stability F4 with the takeover/join protocols P1/P2, handle secrecy H, \
      and the control invariant C(r) of the racing fiber (raw/cats-effect/2026-11-10-race-invariant-track-p-notes.md). Decision 58 (review 9 R1 survey, track G): the side codes are odd references src0/src1, not \
      data numbers; user code cannot re-run fa/fb by name (RaceWitness.forged_race_sources). A \
      re-run broke no claim before (more user code; the claims are about the root's racePair)." },
  -- Phase 6, track G (guarantee, bracket*)
  { id := "core.IO.bracketFull.kernelDefaultTwin"
    rows := ["core.IO.bracketFull", "core.IO.IOAsync.bracketFull", "kernel.MonadCancel.bracketFull"]
    prop := ``Props.Phase6.Bracket.bracketFullIsKernelDefault
    status := .refuted
    thm := some ``Proofs.Phase6.bracketFullIsKernelDefault_refuted
    bug := some "bugs/CE-0005.yaml"
    note := "Twin: IO.bracketFull (IO.scala:1826-1830) <-> kernel MonadCancel#bracketFull body \
      (K/MonadCancel.scala:447-456) with the IO operations, EqvP, all user functions. \
      Counterexample: acquire = IO.canceled, use throws E5: IO {Errored(E5)} (use(a) is called \
      inside IO.defer before poll unmasks) vs kernel {Canceled}. Reproducer cases A/B (parent \
      cancel). Fixed twin poll(IO.defer(use(a))) agrees with the kernel body on 8 programs \
      (Proofs/Phase6/BracketFullFixed.lean)." },
  { id := "core.IO.bracketFull.kernelDefaultTwin.pureUse"
    rows := ["core.IO.bracketFull", "core.IO.IOAsync.bracketFull", "kernel.MonadCancel.bracketFull"]
    prop := ``Props.Phase6.Bracket.bracketFullIsKernelDefaultPureUse
    status := .«open»
    note := "Ordinary inputs of CE-0005: use is pure (no effect, no throw when called). \
      Smoke-tested (Proofs/Phase6/BracketSmoke.lean, twin_pure_*). A proof for all programs needs \
      a simulation between the two runs: same states up to the closure ids of the two bodies and \
      one extra run-loop iteration, preserved by Sched.tickP over all of Step.lean. \
      Satisfiable (decision 53): Proofs.Phase6.BracketWitness.bracketFullIsKernelDefaultPureUse_satisfiable. \
      Search (Phase 8 batch 8.2, track G): lake exe twinsmoke, 800 random programs with pure use \
      (100 depth 3 base 0, 300 depth 3 base 1000, 400 depth 2 base 5000), exact outcome sets up to \
      3000 states: 737 equal, 0 different, 63 inconclusive (over the bound); wrong function use \
      throws: 7 of 80 different." },
  { id := "laws.MonadCancelLaws.guaranteeIsGuaranteeCase.IO"
    rows := ["laws.MonadCancelLaws.guaranteeIsGuaranteeCase", "core.IO.guarantee", "core.IO.guaranteeCase",
      "core.IO.IOAsync.guarantee", "core.IO.IOAsync.guaranteeCase"]
    prop := ``Props.Phase6.Bracket.guaranteeIsGuaranteeCase
    status := .«open»
    note := "Law L/MonadCancelLaws.scala:28-29 at IO: IO#guarantee (IO.scala:496-501) vs \
      IO#guaranteeCase(_ => fin) (IO.scala:523-530), EqvP, all fa, fin. Believed true: same \
      structure, both report finalizer errors in the error case. Smoke-tested on 14 pairs \
      (law_*); a guarantee that never runs fin breaks it (law_wrongFunction). Open: needs a \
      simulation proof over Step/SchedP for arbitrary fa (closure ids differ, extra user call). \
      Satisfiable (decision 53): Proofs.Phase6.BracketWitness.guaranteeIsGuaranteeCase_satisfiable. \
      Search (Phase 8 batch 8.2, track G): lake exe twinsmoke, 800 random fa trees and finalizers \
      (100 depth 3 base 0, 300 depth 3 base 1000, 400 depth 2 base 5000), exact outcome sets up to \
      3000 states: 763 equal, 0 different, 37 inconclusive (over the bound); wrong function \
      finalizer _ => unit: 45 of 80 different." },
  { id := "core.IO.bracket.releaseOnce"
    rows := ["core.IO.bracket", "core.IO.bracketCase", "core.IO.bracketFull"]
    prop := ``Props.Phase6.Bracket.bracketReleaseOnce
    status := .refuted
    thm := some ``Proofs.Phase8.PollInFinalizer.bracketReleaseOnce_refuted
    bug := some "bugs/CE-0140.yaml"
    note := "Refuted 2026-12-14 (Phase 8, track E, CE-0140): use = _ => uncancelable(poll => \
      poll(canceled).onCancel(poll(unit))); the finalizer's poll matches the finalizer mask \
      (IOFiber counter ids), the fiber is unmasked while finalizing, and the run loop drops the \
      remaining finalizers: acquire IO.pure(5) completed, release 0 times (kernel run, \
      Proofs/Phase8/PollInFinalizer.lean). Fixed twin (spec mask model) meets the claim \
      (Proofs/Phase8/PollInFinalizerFixed.lean). Rows: the witness runs IO#bracket, bracketCase, \
      bracketFull; kernel.MonadCancel.bracket is not run (back to todo). Before: Invariant (decision 50): bracket in a child fiber that the parent cancels at any \
      point and joins; release runs exactly once iff acquire completed, every use outcome, all \
      schedules. Restated after review batch 4 (decisions 53, 54): the first form had a marker \
      hypothesis (MarkersOnly) that never held with the others, so it was vacuous. Now the test \
      program is a harness (henv, HLam) with counter cells that only the harness holds; user \
      code u and acquire a0 are arbitrary WellFormed code; hypotheses: use, rel even and \
      WellFormed a0. This fixes the statement, it does not weaken it: it quantifies over the \
      same user code and schedules, and a broken bracket breaks it. Satisfiable: \
      Proofs.Phase6.BracketWitness.bracketReleaseOnce_satisfiable (acquire done, release run, \
      child canceled). Smoke by #guard with the hypotheses checked \
      (test/Phase6/BracketSmokeParent.lean: 18 inputs; a bracket without release breaks it). \
      Open: a universal proof needs an invariant on scheduler states (the onCancel release is on \
      the finalizer stack iff counter 0 > counter 1). Decision 58: closure references are Val.fn; WellFormed holds user code to the available \
      handles (WF.avail), so the batch 6 leaf forgery and the batch 8 F1 source forgery are \
      rejected (Proofs/Phase6/PrivacyExamples.lean). Construction: the counters are the first \
      cells of the run, never given to user code; events capture them." },
  { id := "core.IO.guarantee.finalizerOnce"
    rows := ["core.IO.guarantee", "core.IO.onCancel", "core.IO.uncancelable",
      "core.IOFiber.runLoop.Uncancelable", "core.IOFiber.runLoop.Uncancelable.UnmaskRunLoop",
      "core.IOFiber.prepareFiberForCancelation"]
    prop := ``Props.Phase6.Bracket.guaranteeFinalizerOnce
    status := .refuted
    thm := some ``Proofs.Phase8.PollInFinalizer.guaranteeFinalizerOnce_refuted
    bug := some "bugs/CE-0140.yaml"
    note := "Refuted 2026-12-14 (Phase 8, track E, CE-0140; Phase 8 candidate of decision 11): \
      k = _ => uncancelable(poll => poll(canceled).onCancel(poll(unit))), q = _ => unit. The \
      inner finalizer applies the poll of its own region (id 1); prepareFiberForCancelation masks \
      with masks += 1 = 1, so the poll unmasks the finalizing fiber, and the next iterations call \
      prepareFiberForCancelation(null), which pops the guarantee finalizer without running it and \
      ends the fiber: fa started once, finalizer 0 times (kernel run, schedule 4 picks + 1 \
      preemption). Rows: the run-loop branches and operations that the witness runs. Fixed twin: \
      specMaskModel (Proofs/Phase8/PollInFinalizerFixed.lean). Before: Invariant: IO#guarantee in a child fiber that the parent cancels and joins; the \
      finalizer runs at most once, and it runs if fa started. Restated after review batch 4 \
      like core.IO.bracket.releaseOnce (harness markers, decisions 53, 54); row \
      kernel.MonadCancel.guarantee removed (not mirrored here). Satisfiable: \
      Proofs.Phase6.BracketWitness.guaranteeFinalizerOnce_satisfiable. Smoke by #guard with the \
      hypotheses checked (12 inputs; a guarantee without finalizer breaks it). Open: same \
      missing state invariant as core.IO.bracket.releaseOnce. Decision 58: closure references are Val.fn; WellFormed holds user code to the available \
      handles (WF.avail), so the batch 6 leaf forgery and the batch 8 F1 source forgery are \
      rejected (Proofs/Phase6/PrivacyExamples.lean). Construction: the counters are the first \
      cells of the run, never given to user code; events capture them." },
  -- Phase 8, track E: CE-0140 ordinary inputs (user code never applies a poll)
  { id := "core.IO.guarantee.finalizerOnce.noPoll"
    rows := ["core.IO.guarantee", "core.IO.onCancel", "core.IO.uncancelable",
      "core.IOFiber.prepareFiberForCancelation"]
    prop := ``Props.Phase8.PollInFinalizer.guaranteeFinalizerOnceNoPoll
    status := .«open»
    note := "Phase 8, track E: core.IO.guarantee.finalizerOnce (refuted by CE-0140 with a poll \
      applied in a finalizer) for user code that never applies a poll (UserNoPoll: no \
      UnmaskRunLoop in any program user code returns). Ordinary-input rule (AGENTS.md). The \
      CE-0140 witness breaks the hypothesis (its finalizer applies the poll). Smoke: \
      test/Phase6/BracketSmokeParent.lean (12 guarantee inputs, no poll in user code): 0 \
      violations; the fixed-twin family of Proofs/Phase8/PollInFinalizerFixed.lean; lake exe \
      bracketsmoke 200000 0 nopoll (batch 8.1): 200,000 random runs, 0 violations; it drew 484 \
      of the 847 inputs (review batch 22: for bracket only acquires 1, 3, 5; schedules preempt at \
      every fourth step). Rerun with the repaired draws (batch 8.3, track R): bracketsmoke \
      200000 11000000 nopoll: 847 of 847 inputs drawn (each acquire 121 of 121), 0 violations, \
      wrong functions break 3,221 of the 20,000 checked runs; bracketsmoke 100000 11500000 \
      bodypoll: 924 of 924 inputs (77 of 77 with a poll in the body), 0 violations, 1,552 \
      breaks. The class \
      excludes user code that applies any poll, also in a body (review batch 21, C5). Middle \
      class (poll applied in a body, never in a finalizer): lake exe bracketsmoke 100000 3000000 \
      bodypoll (batch 8.2, track G): 100,000 runs, 528 distinct inputs, 0 violations. Wrong \
      functions of the harness: g = 3 (no finalizer; g = 2 for bracket, no release) break the \
      claim (679 breaks in the 10,000 checked runs of that search). Open: needs \
      the state invariant of core.IO.bracket.releaseOnce (the finalizer is on the stack iff fa \
      started and it did not run) plus: with no user UnmaskRunLoop, no poll matches while \
      finalizing." },
  { id := "core.IO.bracket.releaseOnce.noPoll"
    rows := ["core.IO.bracket", "core.IO.bracketCase", "core.IO.bracketFull"]
    prop := ``Props.Phase8.PollInFinalizer.bracketReleaseOnceNoPoll
    status := .«open»
    note := "Phase 8, track E: core.IO.bracket.releaseOnce (refuted by CE-0140) for user code and \
      an acquire program that never apply a poll (the bracketFull mirror still applies its own \
      poll to use). Ordinary-input rule (AGENTS.md). Smoke: test/Phase6/BracketSmokeParent.lean \
      (18 inputs, no poll in user code): 0 violations; lake exe bracketsmoke (200,000 random \
      runs, nopoll, batch 8.1): 0 violations, but it drew 484 of the 847 inputs (for bracket only \
      acquires 1, 3, 5: never pure(5), error(9), sleep(2) >> ...; review batch 22). Rerun with the \
      repaired draws (batch 8.3, track R): bracketsmoke 200000 11000000 nopoll: 847 of 847 \
      inputs, each of the 6 acquires in 121 of 121 inputs and about 16,670 runs, 0 violations; \
      bodypoll 100000 11500000: 924 of 924 inputs, 0 violations. The class excludes user code that \
      applies any poll, also in a body (review batch 21, C5). Middle class (poll applied in a \
      body, never in the release): bracketsmoke bodypoll (100,000 runs, 528 distinct inputs, \
      both g; batch 8.2): 0 violations. Wrong functions of the harness: g = 2 (no release), g = 3 (no \
      finalizer). Open: same state invariant as \
      core.IO.guarantee.finalizerOnce.noPoll." },
  -- Phase 6, track M (memoize)
  { id := "core.IO.memoize.noStuckGet"
    rows := ["core.IO.memoize", "kernel.GenConcurrent.memoize"]
    prop := ``Props.Phase6.Memoize.memoizeNoStuckGet
    status := .refuted
    thm := some ``Proofs.Phase6.memoizeNoStuckGet_refuted
    bug := some "bugs/CE-0030.yaml"
    note := "IO#memoize = kernel GenConcurrent#memoize with IOAsync (no IO twin). Two get fibers, \
      all WellFormed fa, all PChoice schedules: a blocked run never has a Finished memo. \
      Counterexample: fa = IO.canceled, one preemption of the second get between state.get and \
      state.flatModifyFull; flatModifyFull returns canceled *> never without poll (masked), so \
      the get waits forever (K/GenConcurrent.scala:91-92). Fixed twin poll(fromEither(..).flatten) \
      completes on all one-preemption schedules < 120 for 7 fa (canceled, pure, raiseError, \
      emit >> canceled, start(emit) >> canceled, cede >> canceled with a 2-preemption grid, \
      uncancelable(_ => canceled)); v3.7.1 is stuck exactly for the self-canceling fa \
      (Proofs/Phase6/MemoizeFixed.lean). Hypothesis satisfiable: MemoizeStuck.fa_wf; observed \
      memo cell not forgeable (Proofs/Phase6/MemoizeSat.lean, decision 54). Decision 58 (review 9 R1 survey, track G): fa's code is the odd reference faSrc, not the \
      number 0, and the test closures (constFa) are not public, so user code cannot name fa \
      (MemoizeSat.forged_source, forged_constFa). It can still run fa again through its own \
      cell k: srcIO fa (.ref k) is k.update(_ + 1) *> fa, and the Memoize/Timeout closures with \
      a source field are public (review 10, D1). Scala can do the same by recursion (def fa = \
      IO.ref(0).flatMap(r => (r.update(_ + 1) *> fa).timeout(..))), so this is ordinary user \
      code, not a forgery. No claim breaks: the counter of atMostOnce is cell 0, allocated \
      first, never given to user code, so a user cell k is never cell 0; noStuckGet and \
      getsAgree are about the tested memo cell and the two get fibers." },
  { id := "core.IO.memoize.getsAgree"
    rows := ["core.IO.memoize", "kernel.GenConcurrent.memoize"]
    prop := ``Props.Phase6.Memoize.memoizeGetsAgree
    status := .«open»
    note := "Two concurrent gets observe the same outcome when the root completes (all \
      WellFormed fa, all PChoice schedules). Smoke: 9 fa x 400 random schedules, 0 violations; a \
      memoize without cache breaks it (test/Phase6/MemoizeSmoke.lean). Satisfiability witness \
      (decision 53): MemoizeSat.getsAgree_sat (fa = IO.cede: a get subscribes during the \
      evaluation, root completes with a pair). Open: a proof for all fa \
      needs a state invariant over SchedP (memo cell, deferred cell, go fiber outcome). Decision 58 (review 9 R1 survey, track G): fa's code is the odd reference faSrc, not the \
      number 0, and the test closures (constFa) are not public, so user code cannot name fa \
      (MemoizeSat.forged_source, forged_constFa). It can still run fa again through its own \
      cell k: srcIO fa (.ref k) is k.update(_ + 1) *> fa, and the Memoize/Timeout closures with \
      a source field are public (review 10, D1). Scala can do the same by recursion (def fa = \
      IO.ref(0).flatMap(r => (r.update(_ + 1) *> fa).timeout(..))), so this is ordinary user \
      code, not a forgery. No claim breaks: the counter of atMostOnce is cell 0, allocated \
      first, never given to user code, so a user cell k is never cell 0; noStuckGet and \
      getsAgree are about the tested memo cell and the two get fibers. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      memosmoke 40000 11000000 150 and 20000 11500000 400: 0 violations, counter at most \
      1; stuck only for the CE-0030 fa, fixed twin never stuck; the wrong function get := \
      fa breaks getsAgree in every run." },
  { id := "core.IO.memoize.atMostOnce"
    rows := ["core.IO.memoize", "kernel.GenConcurrent.memoize"]
    prop := ``Props.Phase6.Memoize.memoizeAtMostOnce
    status := .«open»
    note := "Without a cancel from the program, fa starts at most once (counter <= 1 in every \
      reachable state of countedTwoGets). Smoke: 9 fa x 400 random schedules, max 1; a memoize \
      without cache gives 2 (test/Phase6/MemoizeSmoke.lean). Satisfiability witness: \
      MemoizeSat.atMostOnce_sat (counter 1, a get during the evaluation). Counter and memo cell \
      not forgeable (MemoizeSat.forged_*). Open: same missing invariant as \
      core.IO.memoize.getsAgree (at most one Evaluating transition while no get is canceled). Decision 58 (review 9 R1 survey, track G): fa's code is the odd reference faSrc, not the \
      number 0, and the test closures (constFa) are not public, so user code cannot name fa \
      (MemoizeSat.forged_source, forged_constFa). It can still run fa again through its own \
      cell k: srcIO fa (.ref k) is k.update(_ + 1) *> fa, and the Memoize/Timeout closures with \
      a source field are public (review 10, D1). Scala can do the same by recursion (def fa = \
      IO.ref(0).flatMap(r => (r.update(_ + 1) *> fa).timeout(..))), so this is ordinary user \
      code, not a forgery. No claim breaks: the counter of atMostOnce is cell 0, allocated \
      first, never given to user code, so a user cell k is never cell 0; noStuckGet and \
      getsAgree are about the tested memo cell and the two get fibers. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      memosmoke 40000 11000000 150 and 20000 11500000 400: 0 violations, counter at most \
      1; stuck only for the CE-0030 fa, fixed twin never stuck; the wrong function get := \
      fa breaks getsAgree in every run." },
  -- Phase 6, track Res (Resource use/allocated/both)
  { id := "kernel.Resource.both.releaseOnce"
    rows := ["kernel.Resource.both", "kernel.Resource.use", "kernel.Resource.fold"]
    prop := ``Props.Phase6.Resource.bothReleasesBoth
    status := .refuted
    thm := some ``Proofs.Phase6.bothReleasesBoth_refuted
    bug := some "bugs/CE-0020.yaml"
    note := "Invariant: Resource.both(A, B).use(f) (Resource.scala:286-314, use = fold with \
      IO.bracketFull), sides are marked make in a harness with a log cell (the token, Ref 0, \
      allocated first); every run that ends: each release tag is logged as often as its acquire \
      tag. Decision 58: closure references are Val.fn; WellFormed libH holds user code to the \
      available handles (WF.avail: held, or own user closures); events and resource codes hold \
      the token; Private = the Phase 5 REnv clauses for non-harness entries (review batch 8 S2); \
      no user-code restriction beyond WellFormed (S1 gone); REnv table entries are Val.fn \
      references, harness entries odd (review batch 9 R1, regression example forge). \
      Counterexample: A's release raises; F.both in the makeCase release cancels the fiber of B's \
      finalizer chain before it starts (one schedule, decide +kernel); all hypotheses proven \
      (also the satisfiability witness). Fixed twin (attempt both chains) satisfies the \
      conclusion on the same input for 120 schedules (Proofs/Phase6/ResourceBothFixed.lean, \
      TwinChecks, kernel) and 600 + 1,500 schedules (smoke); v3.7.1 violates it there. \
      Reproducer: REPRODUCED on 3.7.1, series/3.x, series/3.7.x (fixed copy misses no release)." },
  { id := "kernel.Resource.use.releaseOnce"
    rows := ["kernel.Resource.use", "kernel.Resource.fold", "kernel.Resource.make"]
    prop := ``Props.Phase6.Resource.useReleaseOnce
    status := .«open»
    note := "Invariant (decision 50): make(acq)(rel).use(f) in the harness, directly or under the \
      harness parent that cancels and joins; release tag logged exactly as often as the acquire \
      tag. Decision 58 harness (Val.fn, WF.avail; Private = REnv clauses, S2; table entries are \
      references, review batch 9 R1). Wrong-function: use without release breaks it \
      (Proofs/Phase6/ResourceWrongFunction.lean, noReleaseUse_breaks). \
      Satisfiability witnesses with and without the parent (Proofs/Phase6/ResourceWitness.lean, \
      use_sat). Smoke: hypotheses evaluated, 3 releases x 4 bodies x parent/no parent x 900 \
      schedules (test/Phase6/ResourceSmoke.lean). Open: needs the bracket state invariant of \
      core.IO.bracket.releaseOnce (fold puts make under IO.bracketFull). Search (Phase 8 batch 8.2, track G): lake exe ressmoke 20000 5000000: the witness environment W with an 11-entry constant user table (release rest qa and use f from it, viaParent random; all 242 inputs drawn), one random PChoice schedule per run: 20,000 runs, all done, 0 violations; wrong function use without release breaks 1,677 of the 2,000 checked runs. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      ressmoke 20000 11000000: 242 of 242 inputs, 0 violations; wrong functions break \
      1,211 (use) and 1,044 (flatMap) of 2,000." },
  { id := "kernel.Resource.flatMap.releaseOrder"
    rows := ["kernel.Resource.flatMap", "kernel.Resource.use", "kernel.Resource.fold"]
    prop := ``Props.Phase6.Resource.flatMapReleaseOrder
    status := .«open»
    note := "Invariant: make(A).flatMap(_ => make(B)).use(f) in the harness: each release tag iff its \
      acquire tag, and RB is logged before RA (LIFO; fold nests bracketFull). Decision 58 harness \
      (table entries are references, harness entries odd, review batch 9 R1). \
      Wrong-function: FIFO release order breaks it (ResourceWrongFunction.fifo_breaks). Satisfiability witnesses with \
      and without the parent (ResourceWitness.lean, flat_sat). Smoke: hypotheses evaluated, 24 \
      configurations x 900 schedules. Open: same missing state invariant, for two nested brackets. Search (Phase 8 batch 8.2, track G): lake exe ressmoke 20000 5000000 (same inputs as kernel.Resource.use.releaseOnce): 20,000 runs, all done, 0 violations; wrong function reversed nesting (FIFO order) breaks 1,000 of the 2,000 checked runs. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      ressmoke 20000 11000000: 242 of 242 inputs, 0 violations; wrong functions break \
      1,211 (use) and 1,044 (flatMap) of 2,000." },
  { id := "kernel.Resource.eval.preservesCancelable"
    rows := ["kernel.Resource.eval", "kernel.Resource.allocatedCase"]
    prop := ``Props.Phase6.Resource.resourceEvalPreservesCancelable
    status := .«open»
    note := "Decision 41, the cancelable direction of CE-0002: if masking fa changes fa (EqvP), \
      masking Resource.eval(fa).allocatedCase changes it too. Smoke-tested with exact EqvP sets \
      for 4 programs fa; the over-masking Eval (wrong function) breaks it for IO.canceled \
      (test/Phase6/ResourceSmoke.lean, part 3). Believed true: a masked root never ends \
      Canceled, and alloc keeps every Canceled run of fa. Open: needs that invariant over \
      Step/SchedP. Search (Phase 8 batch 8.2, track G): lake exe ressmoke (1000 random closed fa trees, depth 3, base 5000000; exact EqvP sets, bound 3000): premise true in 187 samples, the implication holds in all 187, 0 violations; premise false 800, inconclusive 13; wrong function overMasked Eval breaks all 187. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      ressmoke part 3 (1000 samples, depth 3, base 11000000, no schedule): premise true \
      in 163, holds in 163, 19 inconclusive; the over-masking wrong function breaks all \
      163." },
  -- Phase 6, batch 6.3 (parTraverseN; Props/Phase6/ParTraverse.lean)
  { id := "core.IO.parTraverseN.resultOrder"
    rows := ["core.IO.parTraverseN", "kernel.GenConcurrent.parTraverseN", "kernel.MiniSemaphore.apply", "kernel.MiniSemaphore.acquire", "kernel.MiniSemaphore.release"]
    prop := ``Props.Phase6.ParTraverse.parTraverseNOrder
    status := .«open»
    note := "If parTraverseN(n)(as)(f) succeeds, the result holds one entry per input in input order \
      (f tagged by the harness as a => f(a).map(b => (a, b)); no lost, duplicated or \
      reordered entry). All user code. All n >= 1, all input lengths, all schedules, all HashSet orders (the supervision Set is a \
      HashSet from 5 elements; any permutation, review 7; difftest by refinement over every \
      child order, review 8). Satisfiable: \
      Proofs.Phase6.ParTraverseWitness.parTraverseNOrder_satisfiable. Smoke: lake exe ptsmoke \
      (a reversed result breaks it). Root: orderRoot (the public harness \
      closure TL.start builds the traversal; TL.tag is not public). Review 7 defect D and \
      review 8 F2 (f that captured the per-input result Deferred, named in a PT field or \
      under .some in a Timeout.fold source) are closed by decision 58: function fields are \
      Val.fn references and WellFormed follows them (WF.avail). Kernel examples: \
      Proofs.Phase6.ParTraversePrivacy; ptsmoke: both forgeries are rejected and break the \
      claim when run. Plausible. Open." },
  { id := "core.IO.parTraverseN.pureSucceeds"
    rows := ["core.IO.parTraverseN", "kernel.GenConcurrent.parTraverseN", "kernel.MiniSemaphore.apply", "kernel.MiniSemaphore.acquire", "kernel.MiniSemaphore.release"]
    prop := ``Props.Phase6.ParTraverse.parTraverseNPureSucceeds
    status := .«open»
    note := "For f(a) = IO.pure(g(a)), every run that stops ends Succeeded(as.map(g)): no deadlock, \
      no error, input order. All n >= 1, all input lengths, all schedules, all HashSet orders (the supervision Set is a \
      HashSet from 5 elements; any permutation, review 7). Satisfiable \
      (parTraverseNPureSucceeds_satisfiable). Smoke: ptsmoke (a dropped result breaks it). \
      Open: needs a liveness and value invariant." },
  { id := "core.IO.parTraverseN.errorAborts"
    rows := ["core.IO.parTraverseN", "kernel.GenConcurrent.parTraverseN", "kernel.MiniSemaphore.apply", "kernel.MiniSemaphore.acquire", "kernel.MiniSemaphore.release"]
    prop := ``Props.Phase6.ParTraverse.parTraverseNErrorAborts
    status := .«open»
    note := "If f(a0) raises e, a0 is among the first n inputs and every other f(a) never completes, \
      every run that stops ends Errored(e) (Scaladoc K/GC:137-139: errors abort the \
      sequence). The sharpest case of errorAbortsGen. All n >= 1, all input lengths, all schedules, all HashSet orders (the supervision Set is a \
      HashSet from 5 elements; any permutation, review 7). Satisfiable \
      (parTraverseNErrorAborts_satisfiable). Smoke: ptsmoke (no cancelAll in the error branch \
      breaks it). Open." },
  { id := "core.IO.parTraverseN.cancelAborts"
    rows := ["core.IO.parTraverseN", "kernel.GenConcurrent.parTraverseN", "kernel.MiniSemaphore.apply", "kernel.MiniSemaphore.acquire", "kernel.MiniSemaphore.release"]
    prop := ``Props.Phase6.ParTraverse.parTraverseNCancelAborts
    status := .«open»
    note := "The same for a self-cancel f(a0) = IO.canceled: every run that stops ends Canceled. All n >= 1, all input lengths, all schedules, all HashSet orders (the supervision Set is a \
      HashSet from 5 elements; any permutation, review 7). \
      Satisfiable (parTraverseNCancelAborts_satisfiable). Smoke: ptsmoke. Open." },
  { id := "core.IO.parTraverseN.succeedsGen"
    rows := ["core.IO.parTraverseN", "kernel.GenConcurrent.parTraverseN", "kernel.MiniSemaphore.apply", "kernel.MiniSemaphore.acquire", "kernel.MiniSemaphore.release"]
    prop := ``Props.Phase6.ParTraverse.parTraverseNSucceedsGen
    status := .«open»
    note := "f(a) = IO.cede k(a) times, then IO.pure(v(a)) (behaviour table, no user code): every run \
      that stops ends Succeeded with the values in input order. All n >= 1, all input lengths, all schedules, all HashSet orders (the supervision Set is a \
      HashSet from 5 elements; any permutation, review 7). \
      Satisfiable (parTraverseNSucceedsGen_satisfiable: 5 inputs, HashSet order reverse). \
      Smoke: ptsmoke (random tables). Open." },
  { id := "core.IO.parTraverseN.errorAbortsGen"
    rows := ["core.IO.parTraverseN", "kernel.GenConcurrent.parTraverseN", "kernel.MiniSemaphore.apply", "kernel.MiniSemaphore.acquire", "kernel.MiniSemaphore.release"]
    prop := ``Props.Phase6.ParTraverse.parTraverseNErrorAbortsGen
    status := .«open»
    note := "Behaviour table with cedes, then pure, raiseError (non-fatal) or never, no cancel: if \
      some input raises and fewer than n inputs before it never complete (so it gets a \
      permit), every run that stops ends Errored(e) with an e that an input raises. Covers \
      siblings that complete, an action that suspends first, an error in an action that \
      starts later, two errors at once (review 7). All n >= 1, all input lengths, all schedules, all HashSet orders (the supervision Set is a \
      HashSet from 5 elements; any permutation, review 7). Satisfiable \
      (parTraverseNErrorAbortsGen_satisfiable). Smoke: ptsmoke (random tables; no cancelAll \
      breaks it). Open." },
  { id := "core.IO.parTraverseN.cancelAbortsGen"
    rows := ["core.IO.parTraverseN", "kernel.GenConcurrent.parTraverseN", "kernel.MiniSemaphore.apply", "kernel.MiniSemaphore.acquire", "kernel.MiniSemaphore.release"]
    prop := ``Props.Phase6.ParTraverse.parTraverseNCancelAbortsGen
    status := .«open»
    note := "The same with IO.canceled in place of the error and no error: every run that stops ends \
      Canceled. All n >= 1, all input lengths, all schedules, all HashSet orders (the supervision Set is a \
      HashSet from 5 elements; any permutation, review 7). Satisfiable (parTraverseNCancelAbortsGen_satisfiable). Smoke: \
      ptsmoke. Open." },
  { id := "core.IO.parTraverseN.atMostN"
    rows := ["core.IO.parTraverseN", "kernel.GenConcurrent.parTraverseN", "kernel.MiniSemaphore.apply", "kernel.MiniSemaphore.acquire", "kernel.MiniSemaphore.release"]
    prop := ``Props.Phase6.ParTraverse.parTraverseNAtMostN
    status := .«open»
    note := "At most n actions run at once (Scaladoc K/GC:132-133): the harness (counter Ref 0) counts \
      the running g(a) inside uncancelable(poll => enter *> poll(g(a)).attempt.onCancel(exit) \
      ...); in every run that stops the highest count is <= n. All user code (WellFormed \
      limLib only; no harness-privacy hypothesis: the HarnessPrivacy module is removed, review 8 \
      S1, decision 58), n >= 1, all inputs, \
      schedules and HashSet orders. Review 8 F3 (user code writes the semaphore state Ref \
      through a Timeout.fold source) is closed by decision 58 (ParTraversePrivacy; ptsmoke: \
      rejected, and it breaks the claim when run). Satisfiable \
      (Limit.parTraverseNAtMostN_satisfiable: n = 1 reached). Wrong function: 1000 permits \
      reaches 2 > 1 (Limit.wideRun_breaks, kernel-checked; ptsmoke). Open." },
  -- Phase 7, track Q: `Queue` (both families as twins)
  { id := "std.Queue.Concurrent.noLoss"
    rows := ["std.Queue.AbstractQueue.offer", "std.Queue.AbstractQueue.tryOffer", "std.Queue.AbstractQueue.take", "std.Queue.AbstractQueue.tryTake", "std.Queue.synchronous", "std.Queue.Synchronous.offer", "std.Queue.Synchronous.tryOffer", "std.Queue.Synchronous.take", "std.Queue.Synchronous.tryTake"]
    prop := ``Props.Phase7.Queue.concNoLoss
    status := .«open»
    note := "No lost element (Concurrent family that never drops: boundedForConcurrent(cap >= 1), \
      unboundedForConcurrent, synchronous; reached for IO by bounded(1), bounded(n >= 65534), bounded(0)): \
      in mode cancelAll, every run that ends Succeeded removes every recorded offered element (SubMulti). \
      Harness (Props/Phase7/Queue.lean, namespace 54): fibers run scripts of \
      offer/tryOffer/take/tryTake/size/cede, each in uncancelable(poll => poll(op).map(record)) \
      (QueueSuite \"not lose data on canceled take\"); a plan cancels fibers after cedes; all scripts, \
      plans, elements, capacities and PChoice schedules (a cancel can land between any two run-loop \
      iterations). No user code, so no WellFormed hypothesis. Satisfiable (QueueWitness.conc_satisfiable: \
      a consumer canceled while it waits). Wrong function: QueueWrongFunction.wDrop_breaks \
      (kernel-checked). Smoke: qsmoke. No tryTakeN op: the claim with tryTakeN is std.Queue.noLossTakeN \
      (refuted, CE-0121; review batch 20, C6). Open." },
  { id := "std.Queue.Async.noLoss"
    rows := ["std.Queue.bounded", "std.Queue.unbounded", "std.Queue.BaseBoundedAsyncQueue.take", "std.Queue.BaseBoundedAsyncQueue.tryTake", "std.Queue.BoundedAsyncQueue.offer", "std.Queue.BoundedAsyncQueue.tryOffer", "std.Queue.BoundedAsyncQueue.unsafeTryOffer", "std.Queue.UnboundedAsyncQueue.offer", "std.Queue.UnboundedAsyncQueue.unsafeOffer", "std.Queue.UnboundedAsyncQueue.tryOffer", "std.Queue.UnboundedAsyncQueue.take", "std.Queue.UnboundedAsyncQueue.tryTake"]
    prop := ``Props.Phase7.Queue.asyncNoLoss
    status := .«open»
    note := "No lost element (Async twins: bounded(1 < cap < 65534) = BoundedAsyncQueue, unbounded = \
      UnboundedAsyncQueue). Async family under sequential consistency (each thunk atomic; QueueAsync \
      module doc). Harness (Props/Phase7/Queue.lean, namespace 54): fibers run scripts of \
      offer/tryOffer/take/tryTake/size/cede, each in uncancelable(poll => poll(op).map(record)) \
      (QueueSuite \"not lose data on canceled take\"); a plan cancels fibers after cedes; all scripts, \
      plans, elements, capacities and PChoice schedules (a cancel can land between any two run-loop \
      iterations). No user code, so no WellFormed hypothesis. Satisfiable \
      (QueueWitness.async_satisfiable). Wrong function: wDropAsync_breaks. Smoke: qsmoke. No tryTakeN op: the claim with tryTakeN is std.Queue.noLossTakeN \
      (refuted, CE-0121; review batch 20, C6). Open." },
  { id := "std.Queue.noLossTakeN"
    rows := ["std.QueueSource.tryTakeN", "std.Queue.BaseBoundedAsyncQueue.tryTakeN", "std.Queue.unbounded", "std.Queue.UnboundedAsyncQueue.tryTake", "std.Queue.AbstractQueue.tryTake", "std.Queue.Synchronous.tryTake", "std.Queue.BaseBoundedAsyncQueue.tryTake"]
    prop := ``Props.Phase7.Dequeue.qNoLossTakeN
    status := .refuted
    thm := some ``Proofs.Phase7.qNoLossTakeN_refuted
    bug := some "bugs/CE-0121.yaml"
    note := "Phase 7; review batch 20, C6. std.Queue.Concurrent.noLoss and std.Queue.Async.noLoss (track Q harness, Props/Phase7/Queue.lean) have no tryTakeN op, so they do not cover it. This entry is the same claim with tryTakeN, in the track D harness (Props/Phase7/Dequeue.lean, namespace 124; it already has tryTakeN): the track Q queues of ConcKeep and AsyncKeep (boundedForConcurrent(cap >= 1), unboundedForConcurrent, synchronous, bounded(1 < cap < 65534) = BoundedAsyncQueue, unbounded = UnboundedAsyncQueue), scripts of the Queue methods and tryTakeN, all plans and PChoice schedules, mode cancelAll. Claim: if the root ends Succeeded, every offered element left the queue. Mirror (Std/QueueFactory.lean tryTakeNIO): the default QueueSource.tryTakeN(maxN, tryTake) loop (QueueSource.scala:53-54, :61-77) for AbstractQueue, Synchronous and UnboundedAsyncQueue (Queue.scala:871, no override); the override BaseBoundedAsyncQueue#tryTakeN (Queue.scala:700-737, one F.delay: buffer.drain, then up to n + 1 offerers notified) for BoundedAsyncQueue (QueueAsync.bTryTakeN). Refuted (CE-0121): Queue.unbounded, one fiber tryOffer(1), tryOffer(2), tryTakeN(Some(2)), canceled between the two tryTake steps of the loop (preemptions at steps 5 and 22): Succeeded, one offered element never removed (Proofs/Phase7/DequeueTakeN.lean, qNoLossTakeN_refuted). An #eval scan also finds the loss for unboundedForConcurrent. Reproducer: reproducers/CE-0121 (Queue.unbounded 20/20 trials lose elements; Queue.bounded(N), BoundedAsyncQueue, 0/20). Without tryTakeN the claim is std.Queue.Concurrent.noLoss and std.Queue.Async.noLoss (open). Difftest of the mirror: op qTryTakeN (see the wiki, Queue families model)." },
  { id := "std.Queue.Concurrent.noDup"
    rows := ["std.Queue.AbstractQueue.offer", "std.Queue.AbstractQueue.tryOffer", "std.Queue.AbstractQueue.take", "std.Queue.AbstractQueue.tryTake", "std.Queue.synchronous", "std.Queue.Synchronous.offer", "std.Queue.Synchronous.tryOffer", "std.Queue.Synchronous.take", "std.Queue.Synchronous.tryTake", "std.Queue.circularBuffer"]
    prop := ``Props.Phase7.Queue.concNoDup
    status := .«open»
    note := "No duplicated or invented element (all Concurrent kinds incl. droppingForConcurrent, \
      circularBuffer): every run that stops removes a sub-multiset of the offered elements. Harness \
      (Props/Phase7/Queue.lean, namespace 54): fibers run scripts of \
      offer/tryOffer/take/tryTake/size/cede, each in uncancelable(poll => poll(op).map(record)) \
      (QueueSuite \"not lose data on canceled take\"); a plan cancels fibers after cedes; all scripts, \
      plans, elements, capacities and PChoice schedules (a cancel can land between any two run-loop \
      iterations). No user code, so no WellFormed hypothesis. Satisfiable \
      (QueueWitness.conc_any_satisfiable). Wrong function: wDup_breaks. Smoke: qsmoke. Open." },
  { id := "std.Queue.Async.noDup"
    rows := ["std.Queue.bounded", "std.Queue.unbounded", "std.Queue.BaseBoundedAsyncQueue.take", "std.Queue.BaseBoundedAsyncQueue.tryTake", "std.Queue.BoundedAsyncQueue.offer", "std.Queue.BoundedAsyncQueue.tryOffer", "std.Queue.BoundedAsyncQueue.unsafeTryOffer", "std.Queue.UnboundedAsyncQueue.offer", "std.Queue.UnboundedAsyncQueue.unsafeOffer", "std.Queue.UnboundedAsyncQueue.tryOffer", "std.Queue.UnboundedAsyncQueue.take", "std.Queue.UnboundedAsyncQueue.tryTake", "std.Queue.dropping", "std.Queue.DroppingAsyncQueue.offer", "std.Queue.DroppingAsyncQueue.tryOffer"]
    prop := ``Props.Phase7.Queue.asyncNoDup
    status := .«open»
    note := "No duplicated or invented element (all Async kinds incl. DroppingAsyncQueue). Async family under \
      sequential consistency (each thunk atomic; QueueAsync module doc). Harness (Props/Phase7/Queue.lean, \
      namespace 54): fibers run scripts of offer/tryOffer/take/tryTake/size/cede, each in \
      uncancelable(poll => poll(op).map(record)) (QueueSuite \"not lose data on canceled take\"); a plan \
      cancels fibers after cedes; all scripts, plans, elements, capacities and PChoice schedules (a cancel \
      can land between any two run-loop iterations). No user code, so no WellFormed hypothesis. \
      Satisfiable (QueueWitness.async_any_satisfiable). Wrong function: wDupAsync_breaks. Smoke: qsmoke. \
      Open." },
  { id := "std.Queue.Concurrent.fifo"
    rows := ["std.Queue.AbstractQueue.offer", "std.Queue.AbstractQueue.tryOffer", "std.Queue.AbstractQueue.take", "std.Queue.AbstractQueue.tryTake", "std.Queue.synchronous", "std.Queue.Synchronous.offer", "std.Queue.Synchronous.tryOffer", "std.Queue.Synchronous.take", "std.Queue.Synchronous.tryTake", "std.Queue.circularBuffer"]
    prop := ``Props.Phase7.Queue.concFifo
    status := .«open»
    note := "FIFO (Queue.scala:31-33): every remover (each script, and the root drain) removes the elements of \
      every producing script in that script's offer order (Sublist; distinct elements, the queue never \
      inspects them); events carry the script index. No \"at most one taker\" hypothesis (review batch \
      11a F1). All Concurrent kinds. Harness (Props/Phase7/Queue.lean, namespace 54): fibers run scripts of \
      offer/tryOffer/take/tryTake/size/cede, each in uncancelable(poll => poll(op).map(record)) \
      (QueueSuite \"not lose data on canceled take\"); a plan cancels fibers after cedes; all scripts, \
      plans, elements, capacities and PChoice schedules (a cancel can land between any two run-loop \
      iterations). No user code, so no WellFormed hypothesis. Satisfiable \
      (QueueWitness.conc_any_satisfiable). Wrong functions: wLifoConc_breaks; wLastIfWaiters_breaks (a take \
      that serves the last element when another taker waits; three consumers). Smoke: qsmoke. Open." },
  { id := "std.Queue.Async.fifo"
    rows := ["std.Queue.bounded", "std.Queue.unbounded", "std.Queue.BaseBoundedAsyncQueue.take", "std.Queue.BaseBoundedAsyncQueue.tryTake", "std.Queue.BoundedAsyncQueue.offer", "std.Queue.BoundedAsyncQueue.tryOffer", "std.Queue.BoundedAsyncQueue.unsafeTryOffer", "std.Queue.UnboundedAsyncQueue.offer", "std.Queue.UnboundedAsyncQueue.unsafeOffer", "std.Queue.UnboundedAsyncQueue.tryOffer", "std.Queue.UnboundedAsyncQueue.take", "std.Queue.UnboundedAsyncQueue.tryTake", "std.Queue.dropping", "std.Queue.DroppingAsyncQueue.offer", "std.Queue.DroppingAsyncQueue.tryOffer"]
    prop := ``Props.Phase7.Queue.asyncFifo
    status := .«open»
    note := "FIFO (Queue.scala:31-33) per remover and per producer, as the Concurrent entry (review batch 11a \
      F1), all Async kinds. Async family under sequential consistency (each thunk \
      atomic; QueueAsync module doc). Harness (Props/Phase7/Queue.lean, namespace 54): fibers run scripts \
      of offer/tryOffer/take/tryTake/size/cede, each in uncancelable(poll => poll(op).map(record)) \
      (QueueSuite \"not lose data on canceled take\"); a plan cancels fibers after cedes; all scripts, \
      plans, elements, capacities and PChoice schedules (a cancel can land between any two run-loop \
      iterations). No user code, so no WellFormed hypothesis. Satisfiable \
      (QueueWitness.async_any_satisfiable). Wrong functions: wLifo_breaks; wLastIfWaitersAsync_breaks. Smoke: \
      qsmoke. Open." },
  { id := "std.Queue.Concurrent.noDeadlock"
    rows := ["std.Queue.AbstractQueue.offer", "std.Queue.AbstractQueue.tryOffer", "std.Queue.AbstractQueue.take", "std.Queue.AbstractQueue.tryTake", "std.Queue.synchronous", "std.Queue.Synchronous.offer", "std.Queue.Synchronous.tryOffer", "std.Queue.Synchronous.take", "std.Queue.Synchronous.tryTake", "std.Queue.circularBuffer"]
    prop := ``Props.Phase7.Queue.concNoDeadlock
    status := .«open»
    note := "No deadlock: in mode cancelAll (the root cancels every fiber, then drains) every run that stops ends \
      Succeeded: canceling waiting offerers and takers (incl. the Synchronous two-phase commit) never \
      hangs. Harness (Props/Phase7/Queue.lean, namespace 54): fibers run scripts of \
      offer/tryOffer/take/tryTake/size/cede, each in uncancelable(poll => poll(op).map(record)) \
      (QueueSuite \"not lose data on canceled take\"); a plan cancels fibers after cedes; all scripts, \
      plans, elements, capacities and PChoice schedules (a cancel can land between any two run-loop \
      iterations). No user code, so no WellFormed hypothesis. Satisfiable \
      (QueueWitness.conc_any_satisfiable). Wrong function: wHangConc_breaks. Smoke: qsmoke. Open." },
  { id := "std.Queue.Async.noDeadlock"
    rows := ["std.Queue.bounded", "std.Queue.unbounded", "std.Queue.BaseBoundedAsyncQueue.take", "std.Queue.BaseBoundedAsyncQueue.tryTake", "std.Queue.BoundedAsyncQueue.offer", "std.Queue.BoundedAsyncQueue.tryOffer", "std.Queue.BoundedAsyncQueue.unsafeTryOffer", "std.Queue.UnboundedAsyncQueue.offer", "std.Queue.UnboundedAsyncQueue.unsafeOffer", "std.Queue.UnboundedAsyncQueue.tryOffer", "std.Queue.UnboundedAsyncQueue.take", "std.Queue.UnboundedAsyncQueue.tryTake", "std.Queue.dropping", "std.Queue.DroppingAsyncQueue.offer", "std.Queue.DroppingAsyncQueue.tryOffer"]
    prop := ``Props.Phase7.Queue.asyncNoDeadlock
    status := .«open»
    note := "No deadlock (all Async kinds). Async family under sequential consistency (each thunk atomic; \
      QueueAsync module doc). Harness (Props/Phase7/Queue.lean, namespace 54): fibers run scripts of \
      offer/tryOffer/take/tryTake/size/cede, each in uncancelable(poll => poll(op).map(record)) \
      (QueueSuite \"not lose data on canceled take\"); a plan cancels fibers after cedes; all scripts, \
      plans, elements, capacities and PChoice schedules (a cancel can land between any two run-loop \
      iterations). No user code, so no WellFormed hypothesis. Satisfiable \
      (QueueWitness.async_any_satisfiable). Wrong function: wHangAsync_breaks. Smoke: qsmoke. Open." },
  { id := "std.Queue.Concurrent.takerLiveness"
    rows := ["std.Queue.AbstractQueue.offer", "std.Queue.AbstractQueue.take", "std.Queue.synchronous", "std.Queue.Synchronous.offer", "std.Queue.Synchronous.take"]
    prop := ``Props.Phase7.Queue.concTakerLiveness
    status := .«open»
    note := "No lost wakeup: pure producers and pure consumers, the plan cancels only consumers, the root joins \
      all consumers: every run that stops ends Succeeded, or stops blocked only with nothing to give \
      (QuietBlock: every recorded offered element removed, every started offer returned). No count \
      hypothesis (review batch 11a L1). Livelock is not seen: outcomesP observes only runs that stop \
      (review batch 11a D5). Concurrent kinds that never drop. Harness (Props/Phase7/Queue.lean, \
      namespace 54): fibers run scripts of offer/tryOffer/take/tryTake/size/cede, each in \
      uncancelable(poll => poll(op).map(record)) (QueueSuite \"not lose data on canceled take\"); a plan \
      cancels fibers after cedes; all scripts, plans, elements, capacities and PChoice schedules (a cancel \
      can land between any two run-loop iterations). No user code, so no WellFormed hypothesis. \
      Satisfiable (QueueWitness.conc_live_satisfiable: the pass-on run and a QuietBlock run). Wrong \
      functions: wNoWake_breaks; wNoPassOn_breaks (no cleanup/notifyNextTaker pass-on, \
      [[take],[take],[offer 1]]); wSyncTakeRaises_breaks (review batch 12 H3: the root records each join \
      outcome; every joined consumer that the plan does not cancel must end Succeeded, JoinsSucceeded). \
      Decision 63 battery: QueueBatteryConc, QueueBatterySync. Smoke: qsmoke. Open." },
  { id := "std.Queue.Async.takerLiveness"
    rows := ["std.Queue.bounded", "std.Queue.unbounded", "std.Queue.BaseBoundedAsyncQueue.take", "std.Queue.BoundedAsyncQueue.offer", "std.Queue.UnboundedAsyncQueue.offer", "std.Queue.UnboundedAsyncQueue.unsafeOffer", "std.Queue.UnboundedAsyncQueue.take"]
    prop := ``Props.Phase7.Queue.asyncTakerLiveness
    status := .«open»
    note := "No lost wakeup (Async twins), as the Concurrent entry: Succeeded or QuietBlock, no count \
      hypothesis (review batch 11a L1); a livelock is not seen (outcomesP observes only runs that stop, D5). Async family under sequential consistency (each thunk atomic; \
      QueueAsync module doc). Harness (Props/Phase7/Queue.lean, namespace 54): fibers run scripts of \
      offer/tryOffer/take/tryTake/size/cede, each in uncancelable(poll => poll(op).map(record)) \
      (QueueSuite \"not lose data on canceled take\"); a plan cancels fibers after cedes; all scripts, \
      plans, elements, capacities and PChoice schedules (a cancel can land between any two run-loop \
      iterations). No user code, so no WellFormed hypothesis. Satisfiable \
      (QueueWitness.async_live_satisfiable). Wrong functions: wNoNotify_breaks; wNoAnywayU_breaks (no \
      notifyAnyway); the join outcomes are recorded and every joined, not canceled consumer must end \
      Succeeded (review batch 12 W3). Decision 63 battery: QueueBatteryAsync. Smoke: qsmoke. Open." },
  { id := "std.Queue.twinSeq"
    rows := ["std.Queue.bounded", "std.Queue.dropping", "std.Queue.unbounded", "std.Queue.AbstractQueue.offer", "std.Queue.AbstractQueue.tryOffer", "std.Queue.AbstractQueue.take", "std.Queue.AbstractQueue.tryTake", "std.Queue.AbstractQueue.size", "std.Queue.BaseBoundedAsyncQueue.take", "std.Queue.BaseBoundedAsyncQueue.tryTake", "std.Queue.BaseBoundedAsyncQueue.size", "std.Queue.BoundedAsyncQueue.offer", "std.Queue.BoundedAsyncQueue.tryOffer", "std.Queue.BoundedAsyncQueue.unsafeTryOffer", "std.Queue.DroppingAsyncQueue.offer", "std.Queue.DroppingAsyncQueue.tryOffer", "std.Queue.UnboundedAsyncQueue.offer", "std.Queue.UnboundedAsyncQueue.unsafeOffer", "std.Queue.UnboundedAsyncQueue.tryOffer", "std.Queue.UnboundedAsyncQueue.take", "std.Queue.UnboundedAsyncQueue.tryTake", "std.Queue.UnboundedAsyncQueue.size"]
    prop := ``Props.Phase7.Queue.twinSeq
    status := .«open»
    note := "Twin (decision 59): the Concurrent and the Async implementation of one factory agree on \
      sequential use: for 2 <= cap < 65534 and the pairs (boundedForConcurrent(cap), bounded(cap)), \
      (droppingForConcurrent(cap), dropping(cap)), (unboundedForConcurrent, unbounded), every script \
      of offer/tryOffer/take/tryTake/size/cede run by one fiber that the root joins gives the same \
      set of (summary, trace) results on both sides (all schedules). Async family under sequential \
      consistency. Satisfiable (QueueWitness.twinSeq_satisfiable: full queue, tryOffer false, FIFO, \
      size). Wrong function: wLifo on the Async side gives another trace (wLifo_twin_breaks). Smoke: \
      qsmoke (twin loop). Open. Phase 8 batch 8.4, track P3: not proven. The P2/P3 method (SingleFiber.halts_of_good, outcomes_of_good and sym_run segments) does not apply: the harness runs the script in a child fiber that the root starts and joins (runs k [s] [] (.join [0])), so two fibers are live and a PChoice can preempt either one. Missing lemma: a two-fiber schedule lemma for start-one-child-then-join (every PChoice run of the root's start and join around the child's script halts with the observation of the run where the child runs alone, then the root's join completes). Further missing (corrected in review batch 24, N3): the seqSpec proofs of both sides (std.Queue.Concurrent.seqSpec, std.Queue.Async.seqSpec) are not enough. SameResults a b s is: for all o in runs a [s] [] (.join [0]), there exists o' in runs b [s] [] (.join [0]) with the same summary and trace; runs is outcomesP (there exist fuel and a PChoice list). seqSpec only constrains the runs that exist, so the check of one direction also needs a run of the other side that halts, for every script and every cap: a progress lemma (for example, the FIFO run of side b with enough fuel halts; as review batch 23 N1). Two more gaps: seqSpec fixes events o.out, and SameResults compares o.out itself (a lemma that every emitted value is an event of the harness closes this); ruleOf gives the same rule to the bounded and the dropping pairs, but block intMax to unboundedForConcurrent and unbounded to unbounded, so the unbounded pair needs a separate argument for scripts that offer intMax elements or more. Batch 8.5, track P4: the generic schedule lemma now exists: Proofs/Phase8/MultiFiber.lean, outcomes_of_spec (any number of fibers; obligations on one step, one resume of a ready task, one preemption, the start state and the halt; SingleFiber.outcomes_of_good is a special case: outcomes_of_good_via_spec). Still missing for this row: a MultiFiber.Spec instance for the start-one-child-then-join harness (run and idle predicates for the product of the root's join-protocol states and the child's script families, with a frame for the shared heap fields conts, handles, trace and ready, and the join callback of the child's done), and sym_run support for two-fiber families (MStep, goodRes_of_mStep). Batch 8.6, track Q: root side of the start-then-join protocol proven for any frame (any root resume tag, idle fiber entry, child entry, heap; Proofs/Phase8/JoinRoot.lean, heavy): j0_to_j8 (child not done: 8 MSteps from joinNext to the suspended contGet; one new cont cell in state waiting, one new handle, the join callback (handles, join s) on the child), rootWoken_resume (run() of the root after the join callback woke it: joined event, then joinNext on the empty join list), j0_done (child done before the join: joined at once), jn_to_cn (done child: cancelAllIO reaches the empty cancel list; then the kind-specific drain). Tools: Proofs/Phase8/MChain.lean (chains of MStep), Proofs/Phase8/MSymRun.lean (msym_run: MStep chains with a free frame; msym_eq: one equation, for example a resume). Still missing: the child side (the script run of each kind as MStep chains with a free frame for conts, handles and ready; a blocking take or offer adds a cont cell and a handle), the coupling invariant and the MultiFiber.Spec instance, and decoder copies with equality proofs for a free capacity (Obj.ofId?, famOf decode the object id). Open. Unbounded pair (review batch 25, N2): a refutation needs scripts with intMax = 2^31 - 1 offers; a Scala reproducer needs about 2^31 list cells (about 48 GB of heap), above the 20 GB memory rule of this project, so it stays a candidate (no bug record)." },
  -- Phase 7, track S (Semaphore, Mutex)
  { id := "std.Semaphore.noLostPermit"
    rows := ["std.Semaphore.apply", "std.Semaphore.acquireN", "std.Semaphore.releaseN",
      "std.Semaphore.tryAcquireN", "std.Semaphore.available", "std.Semaphore.permit",
      "std.Semaphore.acquire", "std.Semaphore.release"]
    prop := ``Props.Phase7.Semaphore.semNoLostPermit
    status := .«open»
    note := "When every user fiber has ended (canceled or joined, AllEnded), available = k + the \
      permits the parent released: no use (permit.use(g), uncancelable(poll => poll(acquireN n) *> \
      releaseN n), tryAcquireN then releaseN), no cancel at any run-loop iteration (all PChoice \
      schedules) and no WellFormed user code (semLib: Bracket and the public SL/ML operations) \
      loses or adds a permit (S:28-35, S:63-65 'restoring any permits it has acquired'). The lock \
      object and the counter Ref 0 are never given to user code. Satisfiable \
      (SemaphoreWitness.semNoLostPermit_satisfiable). semsmoke: 0 violations; wrong functions \
      'leak' (cleanup won = false is F.unit) and 'twice' (releaseN adds 2n) break it; a forging g \
      that captured the state Ref is rejected by WellFormed and breaks it when run. Open: needs a \
      state invariant over Step/SchedP (permits + held + sunk = k + released)." },
  { id := "std.Semaphore.noDeadlock"
    rows := ["std.Semaphore.apply", "std.Semaphore.acquireN", "std.Semaphore.releaseN",
      "std.Semaphore.permit"]
    prop := ``Props.Phase7.Semaphore.semNoDeadlock
    status := .«open»
    note := "Behaviour tables (critical sections: cedes, then pure/raiseError (fatal too)/canceled; \
      no user code, no WellFormed), need <= k: every stopped run either ends Succeeded with \
      available = k + released and a Succeeded join record for every joined, not canceled use whose \
      own code succeeds, or ends fatal. History: first form 'every stopped run ends Succeeded' \
      (HOLLOW, review 11b H1: a fatal error stops the run for every implementation; regression \
      SemaphoreWitness.fatal_regression); 11b form 'not blocked' (HOLLOW, review 12 H2: an available \
      that always raises made the root Errored and met it; now SemaphoreBattery.availRaises). \
      Decision 63 battery (SemaphoreBattery.lean, kernel): every op x {raises, hangs, drops, \
      doubles} of acquire, acquireN, release, releaseN, tryAcquire, tryAcquireN, permit, and \
      {raises, hangs, wrong value} of available, count(raises, hangs) breaks this statement; v3.7.1 \
      meets it on the same inputs (good_*). Satisfiable (semNoDeadlock_satisfiable). Open." },
  { id := "std.Semaphore.permit.atMostK"
    rows := ["std.Semaphore.permit", "std.Semaphore.acquireN", "std.Semaphore.releaseN"]
    prop := ``Props.Phase7.Semaphore.semAtMostK
    status := .«open»
    note := "At most k fibers hold a permit of Semaphore(k) at once: counted uses (enter/exit in \
      the harness counter Ref 0 inside uncancelable(poll => enter *> poll(g).attempt.onCancel(exit) \
      ...)), other uses take permits too, no release acts. All WellFormed user code and schedules. \
      Satisfiable (semAtMostK_satisfiable: two counted uses, highest 1 = k). semsmoke: 0 \
      violations; wrong function 'wide' (Semaphore(k + 1)) breaks it. Open." },
  { id := "std.Mutex.lock.mutualExclusion"
    rows := ["std.Mutex.apply", "std.Mutex.lock", "std.Mutex.ConcurrentImpl.lock", "std.LockQueue.lock"]
    prop := ``Props.Phase7.Semaphore.mutexMutualExclusion
    status := .«open»
    note := "At most one fiber holds the Mutex at once (Mutex.scala:24-28), counted as in \
      std.Semaphore.permit.atMostK; LockQueue (CLH queue of Deferred cells, SyncRef access/CAS) \
      mirror, all WellFormed user code, cancels at any point. Satisfiable \
      (mutexMutualExclusion_satisfiable). semsmoke: 0 violations; wrong function 'no wait' (loop \
      takes every cell as free) breaks it. Open." },
  { id := "std.Mutex.lock.noDeadlock"
    rows := ["std.Mutex.apply", "std.Mutex.lock", "std.LockQueue.lock"]
    prop := ``Props.Phase7.Semaphore.mutexNoDeadlock
    status := .«open»
    note := "Behaviour tables, every user fiber ended: every stopped run either ends Succeeded(()) - \
      the final lock.use(_ => IO.unit) gets the lock (no lost lock, no lost wakeup, canceled waiters \
      hand on their predecessor's cell) - with a Succeeded join record for every joined, not canceled \
      use whose section succeeds, or ends fatal. History: review 11b H1 (first form false with a \
      fatal error), review 12 W2 ('not blocked' let a root Errored pass). Decision 63 battery: lock \
      raises, hangs, doubles break this statement, lock drops breaks mutualExclusion \
      (SemaphoreBattery.lean, kernel). Satisfiable (mutexNoDeadlock_satisfiable). Open." },
  { id := "std.Semaphore.count.atRest"
    rows := ["std.Semaphore.count", "std.Semaphore.acquireN", "std.Semaphore.acquire",
      "std.Semaphore.releaseN", "std.Semaphore.apply"]
    prop := ``Props.Phase7.Semaphore.semCountAtRest
    status := .refuted
    thm := some ``Proofs.Phase7.semCountAtRest_refuted
    bug := some "bugs/CE-0060.yaml"
    note := "When every user fiber has ended nobody waits, so count = available (S:47-53). Refuted: \
      Semaphore(0), two acquires, cancel the second, then the first: count = -1, available = 0 \
      (default FIFO schedule, fuel 92, kernel). A canceled non-head request stays in the queue \
      (reclaim removes only the head, S:168-177), and reclaim(head) with sunk = 0 is releaseN(0) = \
      F.unit, so no sweep reaches it (PR #4648, v3.7.1). Low priority, maybe intended (the PR \
      says 'count may transiently include them'); persistent until the next release. Fixed twin \
      (eager removal, as v3.7.0): Proofs/Phase7/SemaphoreCountFixed.lean (4 inputs x 12 \
      schedules, kernel) and semsmoke. Reproducer: v3.7.1, series/3.x, series/3.7.x." },
  { id := "std.Semaphore.acquireN.fifo"
    rows := ["std.Semaphore.acquireN", "std.Semaphore.releaseN", "std.Semaphore.count",
      "std.Semaphore.available"]
    prop := ``Props.Phase7.Semaphore.semFifo
    status := .«open»
    note := "Strict FIFO (S:58-61): Semaphore(0); the requests n_1..n_m enter the queue in order \
      (the parent spins on (available, count)); after releaseN(r) the longest prefix with sum <= r is \
      served (joins succeed) and count = r - sum. Review batch 13 O1: every spin read happens while \
      requests wait, and must give available = 0 and count = -(sum before F_i) or -(sum up to F_i) \
      (S:38-53; no waiter is canceled, so CE-0060 does not apply); any other pair ends the root \
      Succeeded(Left(pair)), which the claim rejects. All n, r and schedules; no user code. \
      Satisfiable (semFifo_satisfiable). Wrong functions: 'LIFO' (semsmoke), and SemaphoreBattery \
      available_contended / count_contended (wrong only while a fiber waits, kernel; right at rest: \
      contended_ok_at_rest), count_wrongValue. Open." },
  { id := "std.Mutex.lock.semaphoreTwin"
    rows := ["std.Mutex.lock", "std.Mutex.apply", "std.Semaphore.permit", "std.LockQueue.lock"]
    prop := ``Props.Phase7.Semaphore.mutexSemaphoreTwin
    status := .«open»
    note := "Twin (docs/std/mutex.md:6-7, 'Basically, it's a Semaphore with a single available \
      permit'): every (outcome, user trace) of a program with Mutex.lock.use is one of the same \
      program with Semaphore(1).permit.use (one direction; the final heap holds the lock state, so \
      only summary and trace are compared; the trace holds the harness join records). The converse \
      is a different claim and is not registered. v3.7.1 has no Mutex AsyncImpl any more (LockQueue, \
      commit 8deb2fdabe). Satisfiable (mutexSemaphoreTwin_satisfiable). semsmoke samples both sides. \
      Open." },
  { id := "std.CountDownLatch.awaitNotEarly"
    rows := ["std.CountDownLatch.apply", "std.CountDownLatch.State.initial", "std.CountDownLatch.release", "std.CountDownLatch.await", "std.CountDownLatch.ConcurrentCountDownLatch.release", "std.CountDownLatch.ConcurrentCountDownLatch.await"]
    prop := ``Props.Phase7.CountDownLatch.cdlAwaitNotEarly
    status := .«open»
    note := "Phase 7, track L. An await returns only after n release calls began (Scaladoc \
      CountDownLatch.scala:23-27, :39-41). Harness: awaiters ws[j].attempt *> uncancelable(poll => \
      mark 1 *> poll(l.await).onCancel(mark 3) *> mark 2), releasers us[i].attempt *> \
      uncancelable(started += 1 *> l.release *> completed += 1), the root cancels awaiters in \
      cancels, joins all. All user code (WellFormed cdlLib, variant-0 mirror closures only), all n, \
      all PChoice schedules and fuel (every reachable state). Satisfiable (LatchWitness.CDL.\
      awaitNotEarly_sat). Wrong function: variant 1 opens one release early (awaitNotEarly_wrong, \
      cdlAwaitNotEarly_v1_false; smoke 160 of 1500 runs). Smoke: 0 violations in 1500 runs. Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      latchsmoke 15000 11000000 (repaired input draw too): 0 violations, 0 hypothesis \
      failures; every wrong function breaks (CDL v1 2205, v2 1943, v3 2271, v8 7983, v5 \
      15000; CB v1 6808, v4 5691, v2 51, race v3 505, v5 12903, v6 10001)." },
  { id := "std.CountDownLatch.noLostWakeup"
    rows := ["std.CountDownLatch.apply", "std.CountDownLatch.State.initial", "std.CountDownLatch.release", "std.CountDownLatch.await", "std.CountDownLatch.ConcurrentCountDownLatch.release", "std.CountDownLatch.ConcurrentCountDownLatch.await"]
    prop := ``Props.Phase7.CountDownLatch.cdlNoLostWakeup
    status := .«open»
    note := "Phase 7, track L. A blocked run after n release calls has no awaiter left in await, \
      also with canceled and self-canceled awaiters (Scaladoc :33-36). Same harness and \
      quantifiers. Satisfiable (noLostWakeup_sat: blocked by a releaser that never ends). Wrong \
      function: variant 2 never completes signal (noLostWakeup_wrong; smoke 238). Smoke: 0. Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      latchsmoke 15000 11000000 (repaired input draw too): 0 violations, 0 hypothesis \
      failures; every wrong function breaks (CDL v1 2205, v2 1943, v3 2271, v8 7983, v5 \
      15000; CB v1 6808, v4 5691, v2 51, race v3 505, v5 12903, v6 10001)." },
  { id := "std.CountDownLatch.releaseTotal"
    rows := ["std.CountDownLatch.apply", "std.CountDownLatch.State.initial", "std.CountDownLatch.release", "std.CountDownLatch.await", "std.CountDownLatch.ConcurrentCountDownLatch.release", "std.CountDownLatch.ConcurrentCountDownLatch.await"]
    prop := ``Props.Phase7.CountDownLatch.cdlReleaseTotal
    status := .«open»
    note := "Phase 7, track L. In a blocked or done run every release returned (completed = \
      started), also releases after the count reached 0 (one-shot: no-ops, Scaladoc :24-26). \
      Satisfiable (releaseTotal_sat: n = 1, two releases). Wrong function: variant 3 raises \
      after Done (releaseTotal_wrong; smoke 225). Smoke: 0. Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      latchsmoke 15000 11000000 (repaired input draw too): 0 violations, 0 hypothesis \
      failures; every wrong function breaks (CDL v1 2205, v2 1943, v3 2271, v8 7983, v5 \
      15000; CB v1 6808, v4 5691, v2 51, race v3 505, v5 12903, v6 10001)." },
  { id := "std.CyclicBarrier.noEarlyTrip"
    rows := ["std.CyclicBarrier.apply", "std.CyclicBarrier.await"]
    prop := ``Props.Phase7.CyclicBarrier.cbNoEarlyTrip
    status := .«open»
    note := "Phase 7, track L. Without program cancels, passed <= cap * (entered / cap) in every \
      reachable state: each trip needs cap fibers in await (Scaladoc CyclicBarrier.scala:24-34). \
      Harness: group A, cancels, group B awaiters, each us.attempt *> uncancelable(poll => mark 1 \
      *> poll(b.await).onCancel(mark 3) *> mark 2). All user code (WellFormed cbLib), all cap, \
      schedules, fuel. Satisfiable (CB.noEarlyTrip_sat). Wrong function: variant 1 trips at cap - 1 \
      (noEarlyTrip_wrong; smoke 612 of 1500). Smoke: 0. Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      latchsmoke 15000 11000000 (repaired input draw too): 0 violations, 0 hypothesis \
      failures; every wrong function breaks (CDL v1 2205, v2 1943, v3 2271, v8 7983, v5 \
      15000; CB v1 6808, v4 5691, v2 51, race v3 505, v5 12903, v6 10001)." },
  { id := "std.CyclicBarrier.exactGenerations"
    rows := ["std.CyclicBarrier.apply", "std.CyclicBarrier.await"]
    prop := ``Props.Phase7.CyclicBarrier.cbExactGenerations
    status := .«open»
    note := "Phase 7, track L. Without program cancels, a blocked run released only full \
      generations (passed % cap = 0) and fewer than cap fibers wait: no lost wakeup. Satisfiable \
      (exactGenerations_sat). Wrong function: variant 4 never completes unblock \
      (exactGenerations_wrong; smoke 584). Smoke: 0. Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      latchsmoke 15000 11000000 (repaired input draw too): 0 violations, 0 hypothesis \
      failures; every wrong function breaks (CDL v1 2205, v2 1943, v3 2271, v8 7983, v5 \
      15000; CB v1 6808, v4 5691, v2 51, race v3 505, v5 12903, v6 10001)." },
  { id := "std.CyclicBarrier.cancelNoHang"
    rows := ["std.CyclicBarrier.apply", "std.CyclicBarrier.await"]
    prop := ``Props.Phase7.CyclicBarrier.cbCancelNoHang
    status := .«open»
    note := "Phase 7, track L. With program cancels at any point, a blocked run has fewer than cap \
      fibers in await: a canceled await leaves only its own generation (code comment \
      CyclicBarrier.scala:77-78). Satisfiable (cancelNoHang_sat). Wrong function: variant 3 drops \
      the epoch check; the race (A0 canceled while suspended, A1 trips before A0's cleanup task) \
      makes the next generation need cap + 1 (cancelNoHang_wrong, cbCancelNoHang_v3_false; v3.7.1 \
      passes the same schedule, cancelNoHang_v0_race; smoke race shape: v3 20 of 800, v3.7.1 0). Smoke: 0. Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      latchsmoke 15000 11000000 (repaired input draw too): 0 violations, 0 hypothesis \
      failures; every wrong function breaks (CDL v1 2205, v2 1943, v3 2271, v8 7983, v5 \
      15000; CB v1 6808, v4 5691, v2 51, race v3 505, v5 12903, v6 10001)." },
  { id := "std.CyclicBarrier.cancelRemoved"
    rows := ["std.CyclicBarrier.apply", "std.CyclicBarrier.await"]
    prop := ``Props.Phase7.CyclicBarrier.cbCancelRemoved
    status := .«open»
    note := "Phase 7, track L. With as.length < cap (no trip before group B starts, after every \
      cancel returned), passed <= cap * ((entered - canceledIn) / cap) in every state: a canceled \
      await does not count for a trip. The hypothesis restricts the test program (a cancel that \
      loses the race with a trip is covered by cancelNoHang). Satisfiable (cancelRemoved_sat). \
      Wrong function: variant 2 does not re-increment (cancelRemoved_wrong; smoke 3 of 1500 random, 20 of 800 removal shape). Smoke: 0. Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      latchsmoke 15000 11000000 (repaired input draw too): 0 violations, 0 hypothesis \
      failures; every wrong function breaks (CDL v1 2205, v2 1943, v3 2271, v8 7983, v5 \
      15000; CB v1 6808, v4 5691, v2 51, race v3 505, v5 12903, v6 10001)." },
  { id := "std.Queue.Concurrent.seqSpec"
    rows := ["std.Queue.AbstractQueue.offer", "std.Queue.AbstractQueue.tryOffer", "std.Queue.AbstractQueue.take", "std.Queue.AbstractQueue.tryTake", "std.Queue.AbstractQueue.size", "std.Queue.synchronous", "std.Queue.Synchronous.offer", "std.Queue.Synchronous.tryOffer", "std.Queue.Synchronous.take", "std.Queue.Synchronous.tryTake", "std.Queue.Synchronous.size", "std.Queue.circularBuffer"]
    prop := ``Props.Phase7.Queue.concSeqSpec
    status := .«open»
    note := "Sequential specification (decision 63, review batch 12): one fiber runs any script of \
      offer/tryOffer/take/tryTake/size/cede, the root joins it, cancels it and drains; the trace and the \
      summary equal specRun, a FIFO queue with the factory's capacity rule (block, drop, circular, \
      unbounded, synchronous). All schedules. Checks every public operation, so an operation that raises, \
      hangs, drops or doubles its effect breaks it. All Concurrent kinds. Satisfiable (QueueWitness.seqSpec_satisfiable). Battery: \
      QueueBatteryConc (AbstractQueue, 18 rows), QueueBatterySync. Smoke: qsmoke (every kind). Open. Phase 8 batch 8.4, track P3: not proven. The P2/P3 method (SingleFiber.halts_of_good, outcomes_of_good and sym_run segments) does not apply: the harness runs the script in a child fiber that the root starts and joins (runs k [s] [] (.join [0])), so two fibers are live and a PChoice can preempt either one. Missing lemma: a two-fiber schedule lemma for start-one-child-then-join (every PChoice run of the root's start and join around the child's script halts with the observation of the run where the child runs alone, then the root's join completes). Further missing: an invariant of the ScalaQueue state (the Ref holds a queue of the spec's contents and empty taker/offerer queues at every script boundary) for the bounded, dropping, circular, unbounded and synchronous kinds. Batch 8.5, track P4: the generic schedule lemma now exists: Proofs/Phase8/MultiFiber.lean, outcomes_of_spec (any number of fibers; obligations on one step, one resume of a ready task, one preemption, the start state and the halt; SingleFiber.outcomes_of_good is a special case: outcomes_of_good_via_spec). Still missing for this row: a MultiFiber.Spec instance for the start-one-child-then-join harness (run and idle predicates for the product of the root's join-protocol states and the child's script families, with a frame for the shared heap fields conts, handles, trace and ready, and the join callback of the child's done), and sym_run support for two-fiber families (MStep, goodRes_of_mStep). Batch 8.6, track Q: root side of the start-then-join protocol proven for any frame (any root resume tag, idle fiber entry, child entry, heap; Proofs/Phase8/JoinRoot.lean, heavy): j0_to_j8 (child not done: 8 MSteps from joinNext to the suspended contGet; one new cont cell in state waiting, one new handle, the join callback (handles, join s) on the child), rootWoken_resume (run() of the root after the join callback woke it: joined event, then joinNext on the empty join list), j0_done (child done before the join: joined at once), jn_to_cn (done child: cancelAllIO reaches the empty cancel list; then the kind-specific drain). Tools: Proofs/Phase8/MChain.lean (chains of MStep), Proofs/Phase8/MSymRun.lean (msym_run: MStep chains with a free frame; msym_eq: one equation, for example a resume). Still missing: the child side (the script run of each kind as MStep chains with a free frame for conts, handles and ready; a blocking take or offer adds a cont cell and a handle), the coupling invariant and the MultiFiber.Spec instance, and decoder copies with equality proofs for a free capacity (Obj.ofId?, famOf decode the object id). Open. Track Q continuation: child offer on boundedConc 1 runs by msym_run with a free frame (9 MSteps, stops at the script tail); with a free capacity the symbolic run does not finish (33 GB after 6 min): the object id with a free cap blocks Obj.ofId? / famOf. Blocker: an abstract queue-object decoder in the symbolic run (like decM / decB in SymRun.Ctx) with an equality proof for the real decoder. Notes: raw/project-decisions/2026-12-15-phase8-track-q-continuation-notes.md. Batch 8.7, track Q2: the probe above was scratch only (review batch 26 N6); it is now committed: Proofs/Phase8/QueueChild.lean (heavy), probe_offer_cap1 (boundedConc 1, real object id). The free-capacity blocker is solved: the object is a free id o with its decoder equations as hypotheses (QueueDec.DecQ: Obj.ofId? o = some (.abs k cap 0) and famOf o = some .abs; Proofs/Phase8/QueueDec.lean, light), and QueueDec.decQ_objId proves them for objId k cap 0 for all k, cap (no decoder copy). probe_offer_cap: offer on boundedConc cap with 0 < cap, real object id (48 s for the whole module, 1.7 GB; was 33 GB and not finished). Child segments with a free frame (resume tag, callbacks, fiber table, heap except refs), free cap and free contents: offer and tryOffer with room (any AbstractQueue kind), full bounded (offer blocks: suspended, no task enqueued; tryOffer false), full dropping, full circular (head dropped), take and tryTake with an element, tryTake on empty, size, take on empty (blocks). Still missing for this row: the end of the script (the child done step runs the join callback), cede, the Synchronous segments (decoder DecS is proven: decS_syncObjId), the other root join paths (child done between joinNext and joinReg: Right(outcome); between joinReg and contGet: the cont cell holds the value, no suspend), the root drain loop (induction over the contents), and the coupling invariant with the MultiFiber.Spec instance. Open. Notes: raw/project-decisions/2026-12-15-phase8-track-q2-notes.md. Batch 8.8, track Q3: the end states of offer_full_bounded_blocks and take_empty_blocks are now exact (review batch 27 N6; QueueChild.takeBlocked, offerBlocked). New segments, Proofs/Phase8/QueueSegs.lean (heavy), each for a free frame: child start (childNew_resume), child end (child_end_none, child_end_initial: the cont cell of the join goes from initial to the result; child_end_waiting: the cell was waiting, the root is woken and enqueued), cede (cede_seg, cede_resume), the root join positions jp1 to jp8 one MStep at a time with a free cell index and handle, the child done at jp1 to jp4 (joinReg returns Right) and the cell result at jp5 to jp7, the drain loop (dr_loop, induction over the contents, needs the size field equal to the list length), the Synchronous segments (s_tryOffer false, s_tryTake none, s_size 0, s_offer_blocks, s_take_blocks with exact end states) and the root start up to joinNext for each kind (root_init_boundedConc, unboundedConc, droppingConc, circular, synchronous). Still missing: the coupling invariant and the MultiFiber.Spec instance. Blocker (frame problem): both fibers append cont cells and handles; a preemption between the allocation of a fiber and its suspend lets the other fiber append its own cell, so the states in the middle of a segment are not instances of segments stated with h.conts ++ [cell]. Plan: state every position with the cell index and handle as free variables and the shared lists with free suffixes (conts = P ++ cell :: E), make the idle predicate the conjunction of a root view and a child view over one world, and prove that each segment step keeps the other fiber view (a robustness lemma like SingleFiber Param). About 150 positions (every op step of the child, 8 root positions). Open. Notes: raw/project-decisions/2026-12-15-phase8-track-q3-notes.md. Batch 8.9, track Q4: the frame problem is solved for the child ops and the root join. Family chains (Proofs/Phase8/FamChain.lean, heavy): every middle state of a segment is a function of a frame (child: resume tag, callbacks of its entry, fiber table, heap; it owns refs, out, deferreds), and each family is transparent (TrC, TrR: the family at a changed frame is the old state with the changed shared fields), so a preemption at any position leaves the fiber at a position of the same chain. Tactic fsym_run (Proofs/Phase8/FamSymRun.lean, import Lean): proves the chain by the msym_run symbolic run and each transparency fact by definitional unfolding; at an allocation (ioCont, deferredReg) the chain is cut and the next part takes the cell index or the handle as a free parameter with the precondition H.conts[c]? = some cell (fsym_state_c, fsym_state_h, fsym_state_pre). Proofs/Phase8/QueueFam.lean (heavy): all 11 non-blocking child ops (any AbstractQueue kind, free cap, free contents), take on empty (takeA_F, takeB_F, takeC_F) and offer on a full bounded queue (offerA_F, offerB_F, offerC_F) to the suspended state, and the root join protocol jp1 to jp8 over the root frame (jpA_F, jpB_F with the join callback on the child entry, jpC_F). Review batch 28 N5: ConcAny needs 1 <= cap for boundedConc (ConcKeep), so the cap 0 path is outside this row. Still missing: (1) the Synchronous ops and cede, the child start and end, the root done-during-join paths, the drain loop and the root start as family chains (the MChain segments of Q2/Q3 exist; each needs its frame form); (2) the coupling invariant: idle = root view and child view over one world, with ready.Nodup, ready entries = the fibers at a ready position, a join-protocol state (not registered / registered with cell ci and handle hd) that links the child done step to the root position, and the spec bookkeeping events(out) ++ (specRun r q rest).1 = (specRun r [] s).1 with the queue state equal to the spec contents; (3) the MultiFiber.Spec instance (run, idle, init, step, preempt, resume, done, blocked) from (1) and (2), then concSeqSpec_proven. Open. Notes: raw/project-decisions/2026-12-15-phase8-track-q4-notes.md. Batch 8.10, track Q5: gap item (1) done: all remaining segments in frame form (Proofs/Phase8/QueueFam2.lean, heavy): cede, the Synchronous ops (blocking offer and take cut at the two allocations), the three end-of-script steps (no callback, join cell initial, root waiting), the root while the child is live (j0 to jp1, jp3 to jp4, jp4 to jp5, jp5 to jp7, jp7 to jp8), the root after the child is done (done-during-join from j0 and jp4, cell result at jp7, jn to cn, cn to drain, drain turns), the root start of each kind (its 4th step forks the child and lands at j0), run() of the new child and of the woken root at any frame; tactic fsym_step. The root reads the child only at j0 (outcome), jp4 (joinReg) and jp7 (contGet), and every root chain starts there or has no precondition, so no precondition breaks in the middle of a chain (review 29 N7). Reusable parts of gap item (2): Proofs/Phase8/FamFrame.lean (heavy: shared fields of a transparent family are the frame; run() of a paused entry at a later world is the same family at the new frame) and Proofs/Phase8/QueueSpecSteps.lean (light: spec bookkeeping BK, bk_step, bk_block, bk_end). Not done: the child and root chain sets with their next-position lemmas, the run/idle predicates (design: child new/at a family/ceded/blocked/done, root before fork/live/waiting/woken/after done/done, join protocol pre/cell/reg/wait/res/post; cells are owned by fiber field, so HasCell c and the root cell survive the other fiber) and the MultiFiber.Spec instance. Open. Notes: raw/project-decisions/2026-12-15-phase8-track-q5-notes.md." },
  { id := "std.Queue.Async.seqSpec"
    rows := ["std.Queue.bounded", "std.Queue.dropping", "std.Queue.unbounded", "std.Queue.BaseBoundedAsyncQueue.take", "std.Queue.BaseBoundedAsyncQueue.tryTake", "std.Queue.BaseBoundedAsyncQueue.size", "std.Queue.BoundedAsyncQueue.offer", "std.Queue.BoundedAsyncQueue.tryOffer", "std.Queue.BoundedAsyncQueue.unsafeTryOffer", "std.Queue.DroppingAsyncQueue.offer", "std.Queue.DroppingAsyncQueue.tryOffer", "std.Queue.UnboundedAsyncQueue.offer", "std.Queue.UnboundedAsyncQueue.unsafeOffer", "std.Queue.UnboundedAsyncQueue.tryOffer", "std.Queue.UnboundedAsyncQueue.take", "std.Queue.UnboundedAsyncQueue.tryTake", "std.Queue.UnboundedAsyncQueue.size"]
    prop := ``Props.Phase7.Queue.asyncSeqSpec
    status := .«open»
    note := "Sequential specification (decision 63, review batch 12): one fiber runs any script of \
      offer/tryOffer/take/tryTake/size/cede, the root joins it, cancels it and drains; the trace and the \
      summary equal specRun, a FIFO queue with the factory's capacity rule (block, drop, circular, \
      unbounded, synchronous). All schedules. Checks every public operation, so an operation that raises, \
      hangs, drops or doubles its effect breaks it. All Async kinds, under sequential consistency. Satisfiable \
      (QueueWitness.seqSpec_satisfiable). Battery: QueueBatteryAsync (BoundedAsyncQueue, 18 rows). Smoke: \
      qsmoke (every kind). Open. Phase 8 batch 8.4, track P3: not proven. The P2/P3 method (SingleFiber.halts_of_good, outcomes_of_good and sym_run segments) does not apply: the harness runs the script in a child fiber that the root starts and joins (runs k [s] [] (.join [0])), so two fibers are live and a PChoice can preempt either one. Missing lemma: a two-fiber schedule lemma for start-one-child-then-join (every PChoice run of the root's start and join around the child's script halts with the observation of the run where the child runs alone, then the root's join completes). Further missing: the ring-buffer invariant of BoundedAsyncQueue/UnboundedAsyncQueue (head and tail counters, slot array) related to the spec's FIFO list, with the index arithmetic modulo the capacity for any cap < asyncLimit. Batch 8.5, track P4: the generic schedule lemma now exists: Proofs/Phase8/MultiFiber.lean, outcomes_of_spec (any number of fibers; obligations on one step, one resume of a ready task, one preemption, the start state and the halt; SingleFiber.outcomes_of_good is a special case: outcomes_of_good_via_spec). Still missing for this row: a MultiFiber.Spec instance for the start-one-child-then-join harness (run and idle predicates for the product of the root's join-protocol states and the child's script families, with a frame for the shared heap fields conts, handles, trace and ready, and the join callback of the child's done), and sym_run support for two-fiber families (MStep, goodRes_of_mStep). Batch 8.6, track Q: root side of the start-then-join protocol proven for any frame (any root resume tag, idle fiber entry, child entry, heap; Proofs/Phase8/JoinRoot.lean, heavy): j0_to_j8 (child not done: 8 MSteps from joinNext to the suspended contGet; one new cont cell in state waiting, one new handle, the join callback (handles, join s) on the child), rootWoken_resume (run() of the root after the join callback woke it: joined event, then joinNext on the empty join list), j0_done (child done before the join: joined at once), jn_to_cn (done child: cancelAllIO reaches the empty cancel list; then the kind-specific drain). Tools: Proofs/Phase8/MChain.lean (chains of MStep), Proofs/Phase8/MSymRun.lean (msym_run: MStep chains with a free frame; msym_eq: one equation, for example a resume). Still missing: the child side (the script run of each kind as MStep chains with a free frame for conts, handles and ready; a blocking take or offer adds a cont cell and a handle), the coupling invariant and the MultiFiber.Spec instance, and decoder copies with equality proofs for a free capacity (Obj.ofId?, famOf decode the object id). Open. Track Q continuation: child offer on boundedConc 1 runs by msym_run with a free frame (9 MSteps, stops at the script tail); with a free capacity the symbolic run does not finish (33 GB after 6 min): the object id with a free cap blocks Obj.ofId? / famOf. Blocker: an abstract queue-object decoder in the symbolic run (like decM / decB in SymRun.Ctx) with an equality proof for the real decoder. Notes: raw/project-decisions/2026-12-15-phase8-track-q-continuation-notes.md. Batch 8.7, track Q2: the free-capacity blocker is solved for the Concurrent objects (free object id with decoder equations, Proofs/Phase8/QueueDec.lean; child segments in Proofs/Phase8/QueueChild.lean, see std.Queue.Concurrent.seqSpec). The Async objects (QueueAsync.Obj.ofId?) need the same decoder equations and their own segments (ring buffer). Open. Notes: raw/project-decisions/2026-12-15-phase8-track-q2-notes.md. Batch 8.9, track Q4: not attempted; the Concurrent row is not closed yet. The family-chain tools (FamChain, FamSymRun) apply to the Async objects too once their decoder equations exist. Open." },
  { id := "std.CountDownLatch.awaitCompletes"
    rows := ["std.CountDownLatch.apply", "std.CountDownLatch.State.initial", "std.CountDownLatch.release", "std.CountDownLatch.await", "std.CountDownLatch.ConcurrentCountDownLatch.release", "std.CountDownLatch.ConcurrentCountDownLatch.await"]
    prop := ``Props.Phase7.CountDownLatch.cdlAwaitCompletes
    status := .«open»
    note := "Phase 7, track L, decision 63 item 3 (companion success claim), restated after review 13 \
      (H4): for n >= 1 a done root is Succeeded(()) (a root that ends Errored is done too) and no \
      awaiter has status 1: every await that began returned or was canceled, none ended with an \
      error. Same harness and quantifiers. Satisfiable (LatchBattery.CDL.awaitCompletes_sat). Wrong \
      functions: await raises (await_raises_breaks), apply raises (apply_raises_breaks). \
      Decision 63 battery (release/await x raises/hangs/drops/doubles): Proofs/Phase7/LatchBattery.lean, \
      every row breaks one of the four latch statements. Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      latchsmoke 15000 11000000 (repaired input draw too): 0 violations, 0 hypothesis \
      failures; every wrong function breaks (CDL v1 2205, v2 1943, v3 2271, v8 7983, v5 \
      15000; CB v1 6808, v4 5691, v2 51, race v3 505, v5 12903, v6 10001)." },
  { id := "std.CyclicBarrier.awaitCompletes"
    rows := ["std.CyclicBarrier.apply", "std.CyclicBarrier.await"]
    prop := ``Props.Phase7.CyclicBarrier.cbAwaitCompletes
    status := .«open»
    note := "Phase 7, track L, decision 63 item 3 (companion success claim), restated after review 13 \
      (H4): for cap >= 1 a done root is Succeeded(()) and waiting = 0: every await that began \
      returned or was canceled. Same harness, any cancels. Satisfiable \
      (LatchBattery.CB.awaitCompletes_sat). Wrong functions: await raises, apply raises \
      (await_raises_breaks, apply_raises_breaks). Decision 63 battery (apply, await x \
      raises/hangs/drops/doubles): \
      Proofs/Phase7/LatchBattery.lean, every row breaks one of the five barrier statements. Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      latchsmoke 15000 11000000 (repaired input draw too): 0 violations, 0 hypothesis \
      failures; every wrong function breaks (CDL v1 2205, v2 1943, v3 2271, v8 7983, v5 \
      15000; CB v1 6808, v4 5691, v2 51, race v3 505, v5 12903, v6 10001)." },
  { id := "std.CountDownLatch.noDeadlock"
    rows := ["std.CountDownLatch.apply", "std.CountDownLatch.State.initial", "std.CountDownLatch.release", "std.CountDownLatch.await", "std.CountDownLatch.ConcurrentCountDownLatch.release", "std.CountDownLatch.ConcurrentCountDownLatch.await"]
    prop := ``Props.Phase7.CountDownLatch.cdlNoDeadlock
    status := .«open»
    note := "Phase 7, track L, review 13 (H4): for n >= 1, awaiters and at least n releasers with user \
      programs IO.pure(()), any program cancels, all schedules and fuel: the run is never blocked. \
      Satisfiable (LatchBattery.CDL.noDeadlock_sat). Wrong functions: apply hangs \
      (apply_hangs_breaks); smoke: release and await hang. Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      latchsmoke 15000 11000000 (repaired input draw too): 0 violations, 0 hypothesis \
      failures; every wrong function breaks (CDL v1 2205, v2 1943, v3 2271, v8 7983, v5 \
      15000; CB v1 6808, v4 5691, v2 51, race v3 505, v5 12903, v6 10001)." },
  { id := "std.CyclicBarrier.noDeadlock"
    rows := ["std.CyclicBarrier.apply", "std.CyclicBarrier.await"]
    prop := ``Props.Phase7.CyclicBarrier.cbNoDeadlock
    status := .«open»
    note := "Phase 7, track L, review 13 (H4): for cap >= 1 and cap * g awaiters with user programs \
      IO.pure(()), no cancels, all schedules and fuel: the run is never blocked. Satisfiable \
      (LatchBattery.CB.noDeadlock_sat). Wrong functions: apply hangs (apply_hangs_breaks); smoke: \
      await hangs. Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      latchsmoke 15000 11000000 (repaired input draw too): 0 violations, 0 hypothesis \
      failures; every wrong function breaks (CDL v1 2205, v2 1943, v3 2271, v8 7983, v5 \
      15000; CB v1 6808, v4 5691, v2 51, race v3 505, v5 12903, v6 10001)." },
  { id := "std.Supervisor.noLeak"
    rows := ["std.Supervisor.apply", "std.Supervisor.apply#3", "std.Supervisor.supervise", "std.Supervisor.SupervisorImpl.supervise", "std.Supervisor.State.add", "std.Supervisor.State.remove", "std.Supervisor.State.joinAll", "std.Supervisor.State.cancelAll"]
    prop := ``Props.Phase7.Supervisor.supNoLeak
    status := .«open»
    note := "Phase 7, track V: when the root (Supervisor.use, then late supervise calls) is done, no supervised child runs its user code (status 1). Any await, checkRestart None or Some(_ => true), both state kinds, any user programs, nesting tree, all schedules, any map order. Satisfiable (SupervisorWitness.noLeak_sat: a child canceled by the close). Wrong functions: finalizer drops (noLeak_v7, kernel); restart ignores canceled/done (smoke, variant 11). Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      supsmoke 6000 11000000 v0 (repaired input draw too): 0 violations of this statement \
      (4,903 done, 755 blocked); supsmoke 200 11000000: every wrong variant breaks its \
      statements." },
  { id := "std.Supervisor.closedNoRun"
    rows := ["std.Supervisor.supervise", "std.Supervisor.SupervisorImpl.supervise", "std.Supervisor.State.add", "std.Supervisor.apply", "std.Supervisor.apply#3"]
    prop := ``Props.Phase7.Supervisor.supClosedNoRun
    status := .«open»
    note := "Phase 7, track V: in every state, a child whose supervise raised IllegalStateException never started its user code; when the root is done Succeeded(()), every child supervised after use returned got IllegalStateException (Scaladoc SV:97-98). Satisfiable (closedNoRun_sat). Wrong function: add ignores the close (closedNoRun_v9, kernel). Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      supsmoke 6000 11000000 v0: 13 violations, all of part 1 and all with checkRestart = \
      Some(_ => true): a restart reruns the parent child, which calls supervise(child j) \
      again after the close; that second call raises (rejected j = 1) and starts nothing, \
      but child j already started from the first call (runs j = 1). The harness \
      identifies a child by its index, not by the supervise call, so the statement is \
      false in the restart case for a reason in the harness, not in Cats Effect \
      (SV:194-221: restart reruns all of fa). Statement defect; restatement with per-call \
      flags proposed for review \
      (raw/project-decisions/2026-12-14-phase8-track-r-notes.md). No bug record. \
      Restated in batch 8.4, track S (review batch 23, C2): part 1 now has one key per \
      supervise call. The statement runs the keyed program progK (runK): before each \
      supervise(child j) the harness takes a fresh call number n (tick, one atomic user \
      call), the source is srcK s j n, and cells 5 and 6 count the user-code starts and \
      the IllegalStateException flag of call n (a restart reruns the same source, so it \
      counts under the same n). Old part 1 (supClosedNoRunIdxV, kept, not registered): \
      rejected j = 1 -> runs j = 0 per child index; new part 1: rejectedC n = 1 -> \
      runsC n = 0 per call. Part 2 unchanged (per index; a late child has one call). \
      Both values of r, all schedules, map orders and user programs; no new hypothesis. \
      Kernel: closedNoRun_sat (late call 0 rejected, never ran, part 2 flag set), \
      closedNoRun_sat_accepted (an accepted call: runsC 0 = 1), closedNoRun_v9 (add \
      ignores the close: breaks part 2 of the keyed statement). supsmoke 6000 11000000 v0 \
      (keyed form checked in every state of its own progK run, same inputs and \
      schedules): 0 violations of all 7 statements, 0 hypothesis failures; the old \
      per-index form still fails in 13 plain runs (the 13 seeds of track R) and 13 keyed \
      runs; supsmoke 1 <seed> find on each of the 13 seeds: keyed part 1 holds, old \
      form fails. Open; HOLLOW until the next review judges the restatement \
      (raw/project-decisions/2026-12-15-phase8-track-s-notes.md). Review batch 24: \
      FAITHFUL (open). Batch 8.5, track P4 (review 24 N2): mirror variant 13 (no \
      insertResult gate, SV:304-311: the child runs fa at once, checkRestart = None only) \
      breaks part 1 by kernel: closedNoRun_v13 (late call 0, schedule csV13 = 37 picks, \
      preempt, pick 1: rejectedC 0 = 1 and runsC 0 = 1); the same schedule on v3.7.1 \
      keeps runsC 0 = 0 (closedNoRun_v13_sched_v0)." },
  { id := "std.Supervisor.runsOnce"
    rows := ["std.Supervisor.supervise", "std.Supervisor.SupervisorImpl.supervise"]
    prop := ``Props.Phase7.Supervisor.supRunsOnce
    status := .«open»
    note := "Phase 7, track V: without checkRestart, in every state each child started its user code at most once and its finalizer ran at most once. Satisfiable (runsOnce_sat: one start, one finalizer run). Wrong function: supervise doubles (runsOnce_v4, kernel). Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      supsmoke 6000 11000000 v0 (repaired input draw too): 0 violations of this statement \
      (4,903 done, 755 blocked); supsmoke 200 11000000: every wrong variant breaks its \
      statements." },
  { id := "std.Supervisor.awaitJoins"
    rows := ["std.Supervisor.apply", "std.Supervisor.apply#3", "std.Supervisor.supervise", "std.Supervisor.SupervisorImpl.supervise", "std.Supervisor.State.add", "std.Supervisor.State.remove", "std.Supervisor.State.joinAll", "std.Supervisor.State.cancelAll"]
    prop := ``Props.Phase7.Supervisor.supAwaitJoins
    status := .«open»
    note := "Phase 7, track V, decision 63 companion success claim: await = true, no restart, flat, user programs IO.pure(()): a done root is Succeeded(()) and every child has status 2 (joined, not canceled). Satisfiable (awaitJoins_sat). Wrong functions: supervise raises (v1), supervise drops (v3), factory raises (v5), await = true cancels (v12), all kernel. Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      supsmoke 6000 11000000 v0 (repaired input draw too): 0 violations of this statement \
      (4,903 done, 755 blocked); supsmoke 200 11000000: every wrong variant breaks its \
      statements." },
  { id := "std.Supervisor.noDeadlock"
    rows := ["std.Supervisor.apply", "std.Supervisor.apply#3", "std.Supervisor.supervise", "std.Supervisor.SupervisorImpl.supervise", "std.Supervisor.State.add", "std.Supervisor.State.remove", "std.Supervisor.State.joinAll", "std.Supervisor.State.cancelAll"]
    prop := ``Props.Phase7.Supervisor.supNoDeadlock
    status := .«open»
    note := "Phase 7, track V: user programs IO.pure(()), no restart, any await, state kind and nesting (a child supervises a grandchild, racing the finalizer): the run is never blocked. Satisfiable (noDeadlock_sat: the grandchild supervise races the await = true close and raises). Wrong functions: supervise hangs (v2), factory hangs (v6), kernel. Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      supsmoke 6000 11000000 v0 (repaired input draw too): 0 violations of this statement \
      (4,903 done, 755 blocked); supsmoke 200 11000000: every wrong variant breaks its \
      statements." },
  { id := "std.Supervisor.removed"
    rows := ["std.Supervisor.supervise", "std.Supervisor.SupervisorImpl.supervise", "std.Supervisor.State.add", "std.Supervisor.State.remove"]
    prop := ``Props.Phase7.Supervisor.supRemoved
    status := .«open»
    note := "Phase 7, track V: without restart, in a blocked state the supervisor map holds no terminated fiber (a finished child is removed, SV:316-319: no unbounded growth). Satisfiable (removed_sat: a finished child removed, a live one kept). Wrong function: remove never removes (removed_v10, kernel). Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      supsmoke 6000 11000000 v0 (repaired input draw too): 0 violations of this statement \
      (4,903 done, 755 blocked); supsmoke 200 11000000: every wrong variant breaks its \
      statements." },
  { id := "std.Supervisor.cancels"
    rows := ["std.Supervisor.apply", "std.Supervisor.apply#3", "std.Supervisor.State.cancelAll", "std.Supervisor.supervise"]
    prop := ``Props.Phase7.Supervisor.supCancels
    status := .«open»
    note := "Phase 7, track V: await = false, children that sleep (d >= 1), body IO.pure(()) or IO.cede, no restart: when the root is done no child finished its sleep (the close canceled it, Scaladoc SV:121-127). Satisfiable (cancels_sat). Wrong function: await = false joins (cancels_v8, kernel). Open. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      supsmoke 6000 11000000 v0 (repaired input draw too): 0 violations of this statement \
      (4,903 done, 755 blocked); supsmoke 200 11000000: every wrong variant breaks its \
      statements." },
  { id := "std.Dispatcher.runsOnce"
    rows := ["std.Dispatcher.apply", "std.Dispatcher.parallel", "std.Dispatcher.sequential", "std.Dispatcher.parallel#2", "std.Dispatcher.sequential#2", "std.Dispatcher.unsafeToFutureCancelable", "std.Dispatcher.unsafeToFuture", "std.Dispatcher.unsafeRunCancelable", "std.Dispatcher.unsafeRunAndForget", "std.Dispatcher.Worker.run", "std.Dispatcher.Worker.apply", "std.Dispatcher.Executor.apply", "std.Dispatcher.Executor.inplace", "std.Dispatcher.Executor.parallel", "std.Dispatcher.UnsafeAsyncQueue.unsafeOffer", "std.Dispatcher.UnsafeAsyncQueue.take"]
    prop := ``Props.Phase7.Dispatcher.dispRunsOnce
    status := .«open»
    note := "Phase 7, track P7D: in every state each submitted effect started its user code at most once and its finalizer ran at most once. parallel or sequential, any await, any number of workers and worker choices (ThreadLocalRandom), submissions from the use body, a concurrent fiber and after the close, both submission modes, cancels, any user programs, all PChoice schedules, any Supervisor map order. Satisfiable (DispatcherBattery.runsOnce_sat, kernel run R01). Wrong functions: unsafeToFutureCancelable doubles (runsOnce_v4), unsafeRunAndForget doubles (runsOnce_v12). Open." },
  { id := "std.Dispatcher.closedRejects"
    rows := ["std.Dispatcher.apply", "std.Dispatcher.parallel", "std.Dispatcher.sequential", "std.Dispatcher.parallel#2", "std.Dispatcher.sequential#2", "std.Dispatcher.unsafeToFutureCancelable", "std.Dispatcher.unsafeToFuture", "std.Dispatcher.unsafeRunCancelable", "std.Dispatcher.unsafeRunAndForget", "std.Dispatcher.Worker.run", "std.Dispatcher.Worker.apply", "std.Dispatcher.Executor.apply", "std.Dispatcher.Executor.inplace", "std.Dispatcher.Executor.parallel", "std.Dispatcher.UnsafeAsyncQueue.unsafeOffer", "std.Dispatcher.UnsafeAsyncQueue.take"]
    prop := ``Props.Phase7.Dispatcher.dispClosedRejects
    status := .«open»
    note := "Phase 7, track P7D: in every state a submission that threw IllegalStateException never started; when the root is done Succeeded(()), every submission made after use returned threw (Scaladoc DP:130-133, :168-171). Satisfiable (closedRejects_sat, R23). Wrong functions: no closed check (closedRejects_v19), parallel release drops (closedRejects_v15). Open." },
  { id := "std.Dispatcher.seqFifo"
    rows := ["std.Dispatcher.sequential", "std.Dispatcher.sequential#2", "std.Dispatcher.unsafeToFutureCancelable", "std.Dispatcher.unsafeRunAndForget", "std.Dispatcher.Executor.inplace", "std.Dispatcher.Worker.run", "std.Dispatcher.UnsafeAsyncQueue.unsafeOffer", "std.Dispatcher.UnsafeAsyncQueue.take"]
    prop := ``Props.Phase7.Dispatcher.dispSeqFifo
    status := .«open»
    note := "Phase 7, track P7D: sequential, effects submitted by the use body: in every state the start order is increasing (submission order) and at most one effect runs (Scaladoc DP:173-177). Any await, any user programs, both modes, all schedules. Satisfiable (seqFifo_sat, R25: order [0, 1]). Wrong function: sequential takes the parallel executor (seqFifo_v18, schedule sched 50 300: two effects at once). Open." },
  { id := "std.Dispatcher.cancels"
    rows := ["std.Dispatcher.apply", "std.Dispatcher.parallel", "std.Dispatcher.sequential", "std.Dispatcher.parallel#2", "std.Dispatcher.sequential#2", "std.Dispatcher.unsafeToFutureCancelable", "std.Dispatcher.unsafeToFuture", "std.Dispatcher.unsafeRunCancelable", "std.Dispatcher.unsafeRunAndForget", "std.Dispatcher.Executor.parallel", "std.Dispatcher.Executor.inplace", "std.Dispatcher.Worker.run", "std.Dispatcher.Worker.apply"]
    prop := ``Props.Phase7.Dispatcher.dispCancels
    status := .«open»
    note := "Phase 7, track P7D: await = false, effects that sleep (d >= 1), use body IO.pure(()) or IO.cede, no cancel: when the root is done, no effect finished its sleep (the release canceled it, Scaladoc DP:163, :199). Satisfiable (cancels_sat, R27: the effect canceled, status 3). Wrong function: the factory always awaits (cancels_v20). Open." },
  { id := "std.Dispatcher.noDeadlock"
    rows := ["std.Dispatcher.apply", "std.Dispatcher.parallel", "std.Dispatcher.sequential", "std.Dispatcher.parallel#2", "std.Dispatcher.sequential#2", "std.Dispatcher.unsafeToFutureCancelable", "std.Dispatcher.unsafeToFuture", "std.Dispatcher.unsafeRunCancelable", "std.Dispatcher.unsafeRunAndForget", "std.Dispatcher.Worker.run", "std.Dispatcher.Worker.apply", "std.Dispatcher.Executor.apply", "std.Dispatcher.Executor.inplace", "std.Dispatcher.Executor.parallel", "std.Dispatcher.UnsafeAsyncQueue.unsafeOffer", "std.Dispatcher.UnsafeAsyncQueue.take"]
    prop := ``Props.Phase7.Dispatcher.dispNoDeadlock
    status := .«open»
    note := "Phase 7, track P7D: pure effects submitted by the use body, any cancels, any await: the run is never blocked. Satisfiable (noDeadlock_sat, R21, with a cancel). Wrong functions: unsafeToFutureCancelable, unsafeRunAndForget, the cancel action, parallel and sequential never return (noDeadlock_v2, _v10, _v6, _v14_par, _v14_seq); sequential release drops (noDeadlock_v15). Open." },
  { id := "std.Dispatcher.cancelStops"
    rows := ["std.Dispatcher.parallel", "std.Dispatcher.parallel#2", "std.Dispatcher.unsafeToFutureCancelable", "std.Dispatcher.unsafeRunCancelable", "std.Dispatcher.Executor.parallel", "std.Dispatcher.Worker.run", "std.Dispatcher.UnsafeAsyncQueue.unsafeOffer", "std.Dispatcher.UnsafeAsyncQueue.take"]
    prop := ``Props.Phase7.Dispatcher.dispCancelStops
    status := .«open»
    note := "Phase 7, track P7D: parallel, effects that sleep (d >= 1); the use body waits until each effect started, calls its cancel action and waits until the cancel's Future completed: when the root is done every effect was canceled (status 3) (Scaladoc DP:62-66: the cancelation token cancels the effect). Any await, all schedules. Satisfiable (cancelStops_sat, R29). Wrong functions: the cancel action raises or drops (cancelStops_v5, cancelStops_v7). Doubling the cancel is not observable (idempotent: a second cancel of a CancelRequested or Completed registration returns the same Future; a second Finalizer cancels an ended fiber). Open." },
  { id := "std.AtomicCell.evalModify.exclusive"
    rows := ["std.AtomicCell.evalModify", "std.AtomicCell.evalUpdate", "std.AtomicCell.evalGetAndUpdate", "std.AtomicCell.evalUpdateAndGet", "std.AtomicCell.ApplyPartiallyApplied.of", "std.AtomicCell.ApplyPartiallyApplied.empty", "std.AtomicCell.CommonImpl.evalUpdate", "std.AtomicCell.CommonImpl.evalGetAndUpdate", "std.AtomicCell.CommonImpl.evalUpdateAndGet", "std.AtomicCell.ConcurrentImpl.evalModify", "std.AtomicCell.AsyncImpl.evalModify"]
    prop := ``Props.Phase7.AtomicCell.acExclusive
    status := .«open»
    note := "Phase 7, track A. For all user code (UserOK: WellFormed over the public library acLib, no handle at the start), all fibers (op, counted, reader uses), cancels, joins, fuel and PChoice schedules, both implementations: at most one counted eval* effect runs at a time (counter Ref 0 that only the harness holds): highest <= 1 in every reachable state (AtomicCell.scala:24-28: only one fiber can operate on the contents at a time). Satisfiable (AtomicCellWitnessConc.excl_sat). Wrong function: variant 100 (no lock) gives highest 2 (AtomicCellWitnessConc.excl_nolock). Companion success claims: seqSpec, noLostUpdate. Open." },
  { id := "std.AtomicCell.noLostUpdate"
    rows := ["std.AtomicCell.get", "std.AtomicCell.modify", "std.AtomicCell.evalModify", "std.AtomicCell.update", "std.AtomicCell.evalUpdate", "std.AtomicCell.getAndUpdate", "std.AtomicCell.evalGetAndUpdate", "std.AtomicCell.updateAndGet", "std.AtomicCell.evalUpdateAndGet", "std.AtomicCell.ApplyPartiallyApplied.of", "std.AtomicCell.ApplyPartiallyApplied.empty", "std.AtomicCell.CommonImpl.modify", "std.AtomicCell.CommonImpl.evalUpdate", "std.AtomicCell.CommonImpl.evalGetAndUpdate", "std.AtomicCell.CommonImpl.evalUpdateAndGet", "std.AtomicCell.ConcurrentImpl.get", "std.AtomicCell.ConcurrentImpl.evalModify", "std.AtomicCell.AsyncImpl.get", "std.AtomicCell.AsyncImpl.evalModify"]
    prop := ``Props.Phase7.AtomicCell.acNoLostUpdate
    status := .«open»
    note := "Phase 7, track A. Fibers run +1 updates through modify, evalModify, update, evalUpdate, getAndUpdate, evalGetAndUpdate, updateAndGet, evalUpdateAndGet (behaviours: succeed, raise, cancel itself inside the effect) and readers; the parent cedes, cancels, joins; every fiber ends (AllEnded). Claim on every run that stops: Succeeded(fin) after the final get and one more evalUpdate (the lock is free: no deadlock after a raise or a cancel), init + okJoined <= fin <= init + okOps (no lost and no double update; a raised or self-canceled effect writes nothing), joined never-canceled uses: Succeeded when the behaviour succeeds, Errored(bErr) when it raises; each reader's values non-decreasing within [init, fin] (get sees only written values, in order). Satisfiable (AtomicCellWitnessConc.nlu_sat). Wrong function: update drops (AtomicCellWitnessConc.nlu_update_drops). Open." },
  { id := "std.AtomicCell.implTwin"
    rows := ["std.AtomicCell.ApplyPartiallyApplied.of", "std.AtomicCell.ApplyPartiallyApplied.empty", "std.AtomicCell.ConcurrentImpl.get", "std.AtomicCell.ConcurrentImpl.set", "std.AtomicCell.ConcurrentImpl.evalModify", "std.AtomicCell.AsyncImpl.get", "std.AtomicCell.AsyncImpl.set", "std.AtomicCell.AsyncImpl.evalModify"]
    prop := ``Props.Phase7.AtomicCell.acTwin
    status := .«open»
    note := "Phase 7, track A. AsyncImpl (k = 0; AtomicCell[IO].of) and ConcurrentImpl (k = 1; the of of a Concurrent-only F, AtomicCell.scala:133-139, :163-170) are twins: for all user code (UserOK) and harness programs, every halt (fuel, schedule) of one is a halt of the other with the same summary and trace, both directions. Satisfiable (AtomicCellWitnessConc.twin_sat). Wrong functions: a one-sided variant (ConcurrentImpl.get drops, AsyncImpl unchanged) breaks it (AtomicCellTwin.twin_oneSided: kernel run of the AsyncImpl side and a closed-state certificate of all 559 states of the ConcurrentImpl side). A variant that breaks both implementations alike meets it by design; companions acSeqSpec (decision 63 battery, both implementations), acNoLostUpdate and acExclusive reject those (review batch 19, C2). Open." },
  { id := "std.Dequeue.seqSpec"
    rows := ["std.Dequeue.reverse", "std.Dequeue.bounded", "std.Dequeue.unbounded", "std.Dequeue.BoundedDequeue.offerBack", "std.Dequeue.BoundedDequeue.tryOfferBack", "std.Dequeue.BoundedDequeue.takeBack", "std.Dequeue.BoundedDequeue.tryTakeBack", "std.Dequeue.BoundedDequeue.offerFront", "std.Dequeue.BoundedDequeue.tryOfferFront", "std.Dequeue.BoundedDequeue.takeFront", "std.Dequeue.BoundedDequeue.tryTakeFront", "std.Dequeue.BoundedDequeue.reverse", "std.Dequeue.BoundedDequeue.size", "std.Dequeue.State.empty", "std.DequeueSource.takeBack", "std.DequeueSource.tryTakeBack", "std.DequeueSource.tryTakeBackN", "std.DequeueSource.takeFront", "std.DequeueSource.tryTakeFront", "std.DequeueSource.tryTakeFrontN", "std.DequeueSource.take", "std.DequeueSource.tryTake", "std.DequeueSink.offerBack", "std.DequeueSink.tryOfferBack", "std.DequeueSink.tryOfferBackN", "std.DequeueSink.offerFront", "std.DequeueSink.tryOfferFront", "std.DequeueSink.tryOfferFrontN", "std.DequeueSink.offer", "std.DequeueSink.tryOffer", "std.internal.BankersQueue.nonEmpty", "std.internal.BankersQueue.pushFront", "std.internal.BankersQueue.pushBack", "std.internal.BankersQueue.tryPopFront", "std.internal.BankersQueue.tryPopBack", "std.internal.BankersQueue.reverse", "std.internal.BankersQueue.rebalanceConstant", "std.internal.BankersQueue.empty"]
    prop := ``Props.Phase7.Dequeue.dqSeqSpec
    status := .«open»
    note := "Phase 7, track D. Harness Props/Phase7/Dequeue.lean (namespace 124): fibers run scripts, each op in uncancelable(poll => poll(op).map(record)) (QueueSuite pattern), the root cedes and cancels per the plan, cancels or joins, then drains with tryTakeFront (tryTake); no user code (elements are data). Witnesses and wrong functions: Proofs/Phase7/DequeueWitness.lean (HeavyProofs). One fiber, any script of all Dequeue methods (both ends, reverse, size, tryOffer*N, tryTake*N with Some(n) or None), bounded(cap) for every cap (bounded(0) allowed, D:271-272) and unbounded; tryOfferFrontN only with lists of at most one element (longer lists: tryOfferFrontN.atFront, CE-0120). Claim: every run that stops has exactly the trace and summary of a sequential deque with the capacity rule (blocked when a take finds it empty or an offer finds it full). All fuel and PChoice schedules. Satisfiable (dqSeq_sat). Decision 63 battery: all 58 meaningful variants break it (DequeueBattery{A,B}.all_checks). Open. Phase 8 batch 8.4, track P3: not proven. The P2/P3 method (SingleFiber.halts_of_good, outcomes_of_good and sym_run segments) does not apply: the harness runs the script in a child fiber that the root starts and joins (runs k [s] [] (.join [0])), so two fibers are live and a PChoice can preempt either one. Missing lemma: a two-fiber schedule lemma for start-one-child-then-join (every PChoice run of the root's start and join around the child's script halts with the observation of the run where the child runs alone, then the root's join completes). Further missing: a BankersQueue lemma (pushFront, pushBack, tryPopFront, tryPopBack, reverse with rebalanceConstant keep the list front ++ back.reverse of the spec deque) for any length. Batch 8.5, track P4: the generic schedule lemma now exists: Proofs/Phase8/MultiFiber.lean, outcomes_of_spec (any number of fibers; obligations on one step, one resume of a ready task, one preemption, the start state and the halt; SingleFiber.outcomes_of_good is a special case: outcomes_of_good_via_spec). Still missing for this row: a MultiFiber.Spec instance for the start-one-child-then-join harness (run and idle predicates for the product of the root's join-protocol states and the child's script families, with a frame for the shared heap fields conts, handles, trace and ready, and the join callback of the child's done), and sym_run support for two-fiber families (MStep, goodRes_of_mStep). Batch 8.6, track Q: not started. The harness has the same start-then-join shape (runs ... [s] [] (.join [0]), Props/Phase7/Dequeue.lean), so it needs a two-fiber MultiFiber.Spec instance like std.Queue.Concurrent.seqSpec (see that row); Proofs/Phase8/JoinRoot.lean is for the Queue harness environment only, the Dequeue harness needs its own profile for msym_run. Open." },
  { id := "std.Dequeue.tryOfferFrontN.atFront"
    rows := ["std.DequeueSink.tryOfferFrontN"]
    prop := ``Props.Phase7.Dequeue.dqAtFront
    status := .refuted
    thm := some ``Proofs.Phase7.dqAtFront_refuted
    bug := some "bugs/CE-0120.yaml"
    note := "Phase 7, track D. After offerBack of xs and tryOfferFrontN(l) with room for all: the run ends Succeeded, tryOfferFrontN returned [], and the front drain gives the elements of l (any order) then xs (Scaladoc D:468-477: the elements to be put at the front of the queue). Refuted: unbounded, xs = [1], l = [2, 3] drains 2, 1, 3 (the recursion of _tryOfferN, D:497, uses tryOffer = tryOfferBack). Fixed twin (variant 50) checked in Proofs/Phase7/DequeueFrontNFixed.lean (TwinChecks). Reproducer: reproducers/CE-0120." },
  { id := "std.Dequeue.noLoss"
    rows := ["std.Dequeue.reverse", "std.Dequeue.bounded", "std.Dequeue.unbounded", "std.Dequeue.BoundedDequeue.offerBack", "std.Dequeue.BoundedDequeue.tryOfferBack", "std.Dequeue.BoundedDequeue.takeBack", "std.Dequeue.BoundedDequeue.tryTakeBack", "std.Dequeue.BoundedDequeue.offerFront", "std.Dequeue.BoundedDequeue.tryOfferFront", "std.Dequeue.BoundedDequeue.takeFront", "std.Dequeue.BoundedDequeue.tryTakeFront", "std.Dequeue.BoundedDequeue.reverse", "std.Dequeue.BoundedDequeue.size", "std.Dequeue.State.empty", "std.DequeueSource.takeBack", "std.DequeueSource.tryTakeBack", "std.DequeueSource.tryTakeBackN", "std.DequeueSource.takeFront", "std.DequeueSource.tryTakeFront", "std.DequeueSource.tryTakeFrontN", "std.DequeueSource.take", "std.DequeueSource.tryTake", "std.DequeueSink.offerBack", "std.DequeueSink.tryOfferBack", "std.DequeueSink.tryOfferBackN", "std.DequeueSink.offerFront", "std.DequeueSink.tryOfferFront", "std.DequeueSink.tryOfferFrontN", "std.DequeueSink.offer", "std.DequeueSink.tryOffer"]
    prop := ``Props.Phase7.Dequeue.dqNoLoss
    status := .refuted
    thm := some ``Proofs.Phase7.dqNoLoss_refuted
    bug := some "bugs/CE-0121.yaml"
    note := "Phase 7, track D. Harness Props/Phase7/Dequeue.lean (namespace 124): fibers run scripts, each op in uncancelable(poll => poll(op).map(record)) (QueueSuite pattern), the root cedes and cancels per the plan, cancels or joins, then drains with tryTakeFront (tryTake); no user code (elements are data). Witnesses and wrong functions: Proofs/Phase7/DequeueWitness.lean (HeavyProofs). Any scripts and plans, all capacities, all schedules, mode cancelAll. Claim: if the root ends Succeeded, every element that an offer put in (offer returned, tryOffer true, the accepted prefix of tryOffer*N) left the dequeue (take, tryTake, tryTake*N, drain) at least as often. Satisfiable (dqNoLoss_sat). Wrong function: takeFront doubles (dqNoLoss_wrong). Refuted (CE-0121): bounded(10), one fiber tryOffer(1), tryOffer(2), tryTakeN(Some(2)), canceled between the two tryTake steps of _tryTakeN (D:359-377, no mask): Succeeded, one offered element never removed (Proofs/Phase7/DequeueTakeN.lean). Reproducer: reproducers/CE-0121. Fixed twin (variant 70, the loop in uncancelable) meets the claim on the refuting input, 11 schedules (Proofs/Phase7/DequeueTakeNFixed.lean, TwinChecks). Restated without tryTake*N: std.Dequeue.noLossNoTakeN." },
  { id := "std.Dequeue.noLossNoTakeN"
    rows := ["std.Dequeue.reverse", "std.Dequeue.bounded", "std.Dequeue.unbounded", "std.Dequeue.BoundedDequeue.offerBack", "std.Dequeue.BoundedDequeue.tryOfferBack", "std.Dequeue.BoundedDequeue.takeBack", "std.Dequeue.BoundedDequeue.tryTakeBack", "std.Dequeue.BoundedDequeue.offerFront", "std.Dequeue.BoundedDequeue.tryOfferFront", "std.Dequeue.BoundedDequeue.takeFront", "std.Dequeue.BoundedDequeue.tryTakeFront", "std.Dequeue.BoundedDequeue.reverse", "std.Dequeue.BoundedDequeue.size", "std.Dequeue.State.empty", "std.DequeueSource.takeBack", "std.DequeueSource.tryTakeBack", "std.DequeueSource.takeFront", "std.DequeueSource.tryTakeFront", "std.DequeueSource.take", "std.DequeueSource.tryTake", "std.DequeueSink.offerBack", "std.DequeueSink.tryOfferBack", "std.DequeueSink.tryOfferBackN", "std.DequeueSink.offerFront", "std.DequeueSink.tryOfferFront", "std.DequeueSink.tryOfferFrontN", "std.DequeueSink.offer", "std.DequeueSink.tryOffer"]
    prop := ``Props.Phase7.Dequeue.dqNoLossNoTakeN
    status := .«open»
    note := "Phase 7, track D. Harness Props/Phase7/Dequeue.lean (namespace 124): fibers run scripts, each op in uncancelable(poll => poll(op).map(record)) (QueueSuite pattern), the root cedes and cancels per the plan, cancels or joins, then drains with tryTakeFront (tryTake); no user code (elements are data). Witnesses and wrong functions: Proofs/Phase7/DequeueWitness.lean (HeavyProofs). As std.Dequeue.noLoss (refuted, CE-0121) for scripts without tryTakeBackN / tryTakeFrontN: any other scripts and plans, all capacities, all schedules, mode cancelAll. Claim: if the root ends Succeeded, every element that an offer put in left the dequeue at least as often (a canceled take either leaves the element or returns it, issue #2920). Satisfiable (dqNoLoss_sat, no tryTake*N). Wrong function: takeFront doubles (dqNoLossNoTakeN_wrong). Smoke: 0 failures (tools/DqSmoke). Open." },
  { id := "std.Dequeue.noDup"
    rows := ["std.Dequeue.reverse", "std.Dequeue.bounded", "std.Dequeue.unbounded", "std.Dequeue.BoundedDequeue.offerBack", "std.Dequeue.BoundedDequeue.tryOfferBack", "std.Dequeue.BoundedDequeue.takeBack", "std.Dequeue.BoundedDequeue.tryTakeBack", "std.Dequeue.BoundedDequeue.offerFront", "std.Dequeue.BoundedDequeue.tryOfferFront", "std.Dequeue.BoundedDequeue.takeFront", "std.Dequeue.BoundedDequeue.tryTakeFront", "std.Dequeue.BoundedDequeue.reverse", "std.Dequeue.BoundedDequeue.size", "std.Dequeue.State.empty", "std.DequeueSource.takeBack", "std.DequeueSource.tryTakeBack", "std.DequeueSource.tryTakeBackN", "std.DequeueSource.takeFront", "std.DequeueSource.tryTakeFront", "std.DequeueSource.tryTakeFrontN", "std.DequeueSource.take", "std.DequeueSource.tryTake", "std.DequeueSink.offerBack", "std.DequeueSink.tryOfferBack", "std.DequeueSink.tryOfferBackN", "std.DequeueSink.offerFront", "std.DequeueSink.tryOfferFront", "std.DequeueSink.tryOfferFrontN", "std.DequeueSink.offer", "std.DequeueSink.tryOffer"]
    prop := ``Props.Phase7.Dequeue.dqNoDup
    status := .«open»
    note := "Phase 7, track D. Harness Props/Phase7/Dequeue.lean (namespace 124): fibers run scripts, each op in uncancelable(poll => poll(op).map(record)) (QueueSuite pattern), the root cedes and cancels per the plan, cancels or joins, then drains with tryTakeFront (tryTake); no user code (elements are data). Witnesses and wrong functions: Proofs/Phase7/DequeueWitness.lean (HeavyProofs). Any scripts, plans, modes, capacities, schedules. Claim: each element leaves the dequeue at most as often as the scripts offer it. Satisfiable (dqNoDup_sat). Wrong function: offerBack doubles (dqNoDup_wrong). Open." },
  { id := "std.Dequeue.fifo"
    rows := ["std.Dequeue.bounded", "std.Dequeue.unbounded", "std.Dequeue.BoundedDequeue.offerBack", "std.Dequeue.BoundedDequeue.tryOfferBack", "std.Dequeue.BoundedDequeue.takeFront", "std.Dequeue.BoundedDequeue.tryTakeFront", "std.Dequeue.BoundedDequeue.size", "std.Dequeue.State.empty", "std.DequeueSource.takeFront", "std.DequeueSource.tryTakeFront", "std.DequeueSource.take", "std.DequeueSource.tryTake", "std.DequeueSink.offerBack", "std.DequeueSink.tryOfferBack", "std.DequeueSink.offer", "std.DequeueSink.tryOffer"]
    prop := ``Props.Phase7.Dequeue.dqFifo
    status := .«open»
    note := "Phase 7, track D. Harness Props/Phase7/Dequeue.lean (namespace 124): fibers run scripts, each op in uncancelable(poll => poll(op).map(record)) (QueueSuite pattern), the root cedes and cancels per the plan, cancels or joins, then drains with tryTakeFront (tryTake); no user code (elements are data). Witnesses and wrong functions: Proofs/Phase7/DequeueWitness.lean (HeavyProofs). The Queue methods only (offer = offerBack, tryOffer, take = takeFront, tryTake, size; Queue.scala:31-33, Dequeue extends Queue), distinct elements. Claim: for each consumer (a script or the drain) and each producer script, the elements of that producer that the consumer removed come in the producer's order. Satisfiable (dqFifo_sat). Wrong function: offerBack doubles (dqFifo_wrong). Open." },
  { id := "std.Dequeue.noDeadlock"
    rows := ["std.Dequeue.reverse", "std.Dequeue.bounded", "std.Dequeue.unbounded", "std.Dequeue.BoundedDequeue.offerBack", "std.Dequeue.BoundedDequeue.tryOfferBack", "std.Dequeue.BoundedDequeue.takeBack", "std.Dequeue.BoundedDequeue.tryTakeBack", "std.Dequeue.BoundedDequeue.offerFront", "std.Dequeue.BoundedDequeue.tryOfferFront", "std.Dequeue.BoundedDequeue.takeFront", "std.Dequeue.BoundedDequeue.tryTakeFront", "std.Dequeue.BoundedDequeue.reverse", "std.Dequeue.BoundedDequeue.size", "std.Dequeue.State.empty", "std.DequeueSource.takeBack", "std.DequeueSource.tryTakeBack", "std.DequeueSource.tryTakeBackN", "std.DequeueSource.takeFront", "std.DequeueSource.tryTakeFront", "std.DequeueSource.tryTakeFrontN", "std.DequeueSource.take", "std.DequeueSource.tryTake", "std.DequeueSink.offerBack", "std.DequeueSink.tryOfferBack", "std.DequeueSink.tryOfferBackN", "std.DequeueSink.offerFront", "std.DequeueSink.tryOfferFront", "std.DequeueSink.tryOfferFrontN", "std.DequeueSink.offer", "std.DequeueSink.tryOffer"]
    prop := ``Props.Phase7.Dequeue.dqNoDeadlock
    status := .«open»
    note := "Phase 7, track D. Harness Props/Phase7/Dequeue.lean (namespace 124): fibers run scripts, each op in uncancelable(poll => poll(op).map(record)) (QueueSuite pattern), the root cedes and cancels per the plan, cancels or joins, then drains with tryTakeFront (tryTake); no user code (elements are data). Witnesses and wrong functions: Proofs/Phase7/DequeueWitness.lean (HeavyProofs). Any scripts and plans, all methods, all schedules, mode cancelAll. Claim: every run that stops ends Succeeded(()) (cancel of blocked offers and takes completes; the drain never blocks). Satisfiable (dqNoDeadlock_sat). Wrong function: the bounded factory hangs (dqNoDeadlock_wrong). Open." },
  { id := "std.Dequeue.takerLiveness"
    rows := ["std.Dequeue.reverse", "std.Dequeue.bounded", "std.Dequeue.unbounded", "std.Dequeue.BoundedDequeue.offerBack", "std.Dequeue.BoundedDequeue.tryOfferBack", "std.Dequeue.BoundedDequeue.takeBack", "std.Dequeue.BoundedDequeue.tryTakeBack", "std.Dequeue.BoundedDequeue.offerFront", "std.Dequeue.BoundedDequeue.tryOfferFront", "std.Dequeue.BoundedDequeue.takeFront", "std.Dequeue.BoundedDequeue.tryTakeFront", "std.Dequeue.BoundedDequeue.reverse", "std.Dequeue.BoundedDequeue.size", "std.Dequeue.State.empty", "std.DequeueSource.takeBack", "std.DequeueSource.tryTakeBack", "std.DequeueSource.tryTakeBackN", "std.DequeueSource.takeFront", "std.DequeueSource.tryTakeFront", "std.DequeueSource.tryTakeFrontN", "std.DequeueSource.take", "std.DequeueSource.tryTake", "std.DequeueSink.offerBack", "std.DequeueSink.tryOfferBack", "std.DequeueSink.tryOfferBackN", "std.DequeueSink.offerFront", "std.DequeueSink.tryOfferFront", "std.DequeueSink.tryOfferFrontN", "std.DequeueSink.offer", "std.DequeueSink.tryOffer"]
    prop := ``Props.Phase7.Dequeue.dqTakerLiveness
    status := .«open»
    note := "Phase 7, track D. Harness Props/Phase7/Dequeue.lean (namespace 124): fibers run scripts, each op in uncancelable(poll => poll(op).map(record)) (QueueSuite pattern), the root cedes and cancels per the plan, cancels or joins, then drains with tryTakeFront (tryTake); no user code (elements are data). Witnesses and wrong functions: Proofs/Phase7/DequeueWitness.lean (HeavyProofs). Producer scripts (offers at either end) and consumer scripts (takes at either end); the plan cancels only consumers; the root joins every consumer. Claim: the run ends Succeeded with every never-canceled consumer joined Succeeded, or it blocks quietly (every offered element was taken and every started offer completed). Satisfiable (dqLive_sat). Wrong function: offerBack drops (dqLive_wrong). Open." },
  { id := "std.Dequeue.queueTwin"
    rows := ["std.Dequeue.bounded", "std.Dequeue.unbounded", "std.Dequeue.BoundedDequeue.offerBack", "std.Dequeue.BoundedDequeue.tryOfferBack", "std.Dequeue.BoundedDequeue.takeFront", "std.Dequeue.BoundedDequeue.tryTakeFront", "std.Dequeue.BoundedDequeue.size", "std.Dequeue.State.empty", "std.DequeueSource.takeFront", "std.DequeueSource.tryTakeFront", "std.DequeueSource.take", "std.DequeueSource.tryTake", "std.DequeueSink.offerBack", "std.DequeueSink.tryOfferBack", "std.DequeueSink.offer", "std.DequeueSink.tryOffer"]
    prop := ``Props.Phase7.Dequeue.dqQueueTwin
    status := .«open»
    note := "Phase 7, track D. Twins (Dequeue extends Queue, D:27): Dequeue.bounded(cap) and Queue.boundedForConcurrent(cap) for cap >= 1 (track Q mirror; Dequeue _take always releases an offerer, Queue checks size - 1 < capacity), Dequeue.unbounded and Queue.unboundedForConcurrent. One fiber, any script of the Queue methods: every halt of one is a halt of the other with the same summary and trace, both directions. Statement DqQueueTwinV v with dqQueueTwin = DqQueueTwinV 0 (the variant applies to the dequeue side only). Satisfiable (DequeueWitness.dqTwin_sat). One-sided wrong function (review batch 20, C3): variant vcode 2 2 (tryOfferBack drops on the dequeue side) breaks it, kernel refutation DequeueTwin.twin_oneSided : not DqQueueTwinV (vcode 2 2) (cap 1, script [tryOffer(1)], direction queue to dequeue; closed-state certificate of the dequeue side, 1,085 states, HeavyProofs); dqTwin_wrong is only a one-run comparison. Companion: std.Dequeue.seqSpec (dqSeqSpec; decision 63 battery, 58 rows) rejects the wrong functions that break both sides in the same way. Weak: with one fiber the known code difference (_take releases an offerer without the size - 1 < capacity check) cannot show. Open." },
  { id := "std.PQueue.seqSpec"
    rows := ["std.PQueue.bounded", "std.PQueue.unbounded", "std.PQueue.PQueueImpl.Ord", "std.PQueue.PQueueImpl.offer", "std.PQueue.PQueueImpl.tryOffer", "std.PQueue.PQueueImpl.take", "std.PQueue.PQueueImpl.tryTake", "std.PQueue.PQueueImpl.size", "std.PQueue.State.empty", "std.PQueueSource.tryTakeN", "std.PQueueSink.tryOfferN", "std.internal.BinomialHeap.Ord", "std.internal.BinomialHeap.nonEmpty", "std.internal.BinomialHeap.insert", "std.internal.BinomialHeap.insert#2", "std.internal.BinomialHeap.take", "std.internal.BinomialHeap.tryTake", "std.internal.BinomialHeap.empty", "std.internal.BinomialHeap.apply", "std.internal.BinomialHeap.insert#3", "std.internal.BinomialHeap.merge", "std.internal.BinomialHeap.take#2", "std.internal.BinomialTree.link"]
    prop := ``Props.Phase7.Dequeue.pqSeqSpec
    status := .«open»
    note := "Phase 7, track D. Harness Props/Phase7/Dequeue.lean (namespace 124): fibers run scripts, each op in uncancelable(poll => poll(op).map(record)) (QueueSuite pattern), the root cedes and cancels per the plan, cancels or joins, then drains with tryTakeFront (tryTake); no user code (elements are data). Witnesses and wrong functions: Proofs/Phase7/DequeueWitness.lean (HeavyProofs). One fiber, any script of the PQueue methods, bounded(cap) for every cap and unbounded, any order le that is a total order on the offered elements (reflexive, total, transitive, antisymmetric: ties are equal values, so the undefined order of ties, P:230-231, is not observable). Claim: every take returns the least element; the trace and summary are those of a sequential bag with the capacity rule. Satisfiable (pqSeq_sat). Decision 63 battery: all 30 meaningful variants break it (DequeueBatteryC.all_checks). Open. Phase 8 batch 8.4, track P3: not proven. The P2/P3 method (SingleFiber.halts_of_good, outcomes_of_good and sym_run segments) does not apply: the harness runs the script in a child fiber that the root starts and joins (runs k [s] [] (.join [0])), so two fibers are live and a PChoice can preempt either one. Missing lemma: a two-fiber schedule lemma for start-one-child-then-join (every PChoice run of the root's start and join around the child's script halts with the observation of the run where the child runs alone, then the root's join completes). Further missing: the binomial-heap invariant (BinomialHeap insert and tryTake give the le-minimum of the multiset) for an order le that is total only on the offered elements (TotalOrderOn le (offersOf s)). Batch 8.5, track P4: the generic schedule lemma now exists: Proofs/Phase8/MultiFiber.lean, outcomes_of_spec (any number of fibers; obligations on one step, one resume of a ready task, one preemption, the start state and the halt; SingleFiber.outcomes_of_good is a special case: outcomes_of_good_via_spec). Still missing for this row: a MultiFiber.Spec instance for the start-one-child-then-join harness (run and idle predicates for the product of the root's join-protocol states and the child's script families, with a frame for the shared heap fields conts, handles, trace and ready, and the join callback of the child's done), and sym_run support for two-fiber families (MStep, goodRes_of_mStep). Batch 8.6, track Q: not started. The harness has the same start-then-join shape (runs ... [s] [] (.join [0]), Props/Phase7/Dequeue.lean), so it needs a two-fiber MultiFiber.Spec instance like std.Queue.Concurrent.seqSpec (see that row); Proofs/Phase8/JoinRoot.lean is for the Queue harness environment only, the Dequeue harness needs its own profile for msym_run. Open." },
  { id := "std.PQueue.noLoss"
    rows := ["std.PQueue.bounded", "std.PQueue.unbounded", "std.PQueue.PQueueImpl.Ord", "std.PQueue.PQueueImpl.offer", "std.PQueue.PQueueImpl.tryOffer", "std.PQueue.PQueueImpl.take", "std.PQueue.PQueueImpl.tryTake", "std.PQueue.PQueueImpl.size", "std.PQueue.State.empty", "std.PQueueSource.tryTakeN", "std.PQueueSink.tryOfferN"]
    prop := ``Props.Phase7.Dequeue.pqNoLoss
    status := .refuted
    thm := some ``Proofs.Phase7.pqNoLoss_refuted
    bug := some "bugs/CE-0121.yaml"
    note := "Phase 7, track D. Harness Props/Phase7/Dequeue.lean (namespace 124): fibers run scripts, each op in uncancelable(poll => poll(op).map(record)) (QueueSuite pattern), the root cedes and cancels per the plan, cancels or joins, then drains with tryTakeFront (tryTake); no user code (elements are data). Witnesses and wrong functions: Proofs/Phase7/DequeueWitness.lean (HeavyProofs). As std.Dequeue.noLoss for PQueue, for every order le (no order law: the heap never drops an element whatever le answers). Satisfiable (pqNoLoss_sat). Wrong function: take doubles (pqNoLoss_wrong). Refuted (CE-0121) with le = natLe: bounded(10), the same script and schedule as std.Dequeue.noLoss (QueueSource.tryTakeN, QueueSource.scala:61-77, no mask) (Proofs/Phase7/DequeueTakeN.lean). Reproducer: reproducers/CE-0121. Fixed twin (variant 70, the loop in uncancelable) meets the claim on the refuting input, 11 schedules (Proofs/Phase7/DequeueTakeNFixed.lean, TwinChecks). Restated without tryTakeN: std.PQueue.noLossNoTakeN." },
  { id := "std.PQueue.noLossNoTakeN"
    rows := ["std.PQueue.bounded", "std.PQueue.unbounded", "std.PQueue.PQueueImpl.Ord", "std.PQueue.PQueueImpl.offer", "std.PQueue.PQueueImpl.tryOffer", "std.PQueue.PQueueImpl.take", "std.PQueue.PQueueImpl.tryTake", "std.PQueue.PQueueImpl.size", "std.PQueue.State.empty", "std.PQueueSink.tryOfferN"]
    prop := ``Props.Phase7.Dequeue.pqNoLossNoTakeN
    status := .«open»
    note := "Phase 7, track D. Harness Props/Phase7/Dequeue.lean (namespace 124): fibers run scripts, each op in uncancelable(poll => poll(op).map(record)) (QueueSuite pattern), the root cedes and cancels per the plan, cancels or joins, then drains with tryTakeFront (tryTake); no user code (elements are data). Witnesses and wrong functions: Proofs/Phase7/DequeueWitness.lean (HeavyProofs). As std.PQueue.noLoss (refuted, CE-0121) for scripts without tryTakeN, every order le. Satisfiable (pqNoLoss_sat, no tryTakeN). Wrong function: take doubles (pqNoLossNoTakeN_wrong). Smoke: 0 failures (tools/DqSmoke). Open." },
  { id := "std.PQueue.noDup"
    rows := ["std.PQueue.bounded", "std.PQueue.unbounded", "std.PQueue.PQueueImpl.Ord", "std.PQueue.PQueueImpl.offer", "std.PQueue.PQueueImpl.tryOffer", "std.PQueue.PQueueImpl.take", "std.PQueue.PQueueImpl.tryTake", "std.PQueue.PQueueImpl.size", "std.PQueue.State.empty", "std.PQueueSource.tryTakeN", "std.PQueueSink.tryOfferN"]
    prop := ``Props.Phase7.Dequeue.pqNoDup
    status := .«open»
    note := "Phase 7, track D. Harness Props/Phase7/Dequeue.lean (namespace 124): fibers run scripts, each op in uncancelable(poll => poll(op).map(record)) (QueueSuite pattern), the root cedes and cancels per the plan, cancels or joins, then drains with tryTakeFront (tryTake); no user code (elements are data). Witnesses and wrong functions: Proofs/Phase7/DequeueWitness.lean (HeavyProofs). As std.Dequeue.noDup for PQueue, every order le. Satisfiable (pqNoDup_sat). Wrong function: offer doubles (pqNoDup_wrong). Open." },
  { id := "std.PQueue.noDeadlock"
    rows := ["std.PQueue.bounded", "std.PQueue.unbounded", "std.PQueue.PQueueImpl.Ord", "std.PQueue.PQueueImpl.offer", "std.PQueue.PQueueImpl.tryOffer", "std.PQueue.PQueueImpl.take", "std.PQueue.PQueueImpl.tryTake", "std.PQueue.PQueueImpl.size", "std.PQueue.State.empty", "std.PQueueSource.tryTakeN", "std.PQueueSink.tryOfferN"]
    prop := ``Props.Phase7.Dequeue.pqNoDeadlock
    status := .«open»
    note := "Phase 7, track D. Harness Props/Phase7/Dequeue.lean (namespace 124): fibers run scripts, each op in uncancelable(poll => poll(op).map(record)) (QueueSuite pattern), the root cedes and cancels per the plan, cancels or joins, then drains with tryTakeFront (tryTake); no user code (elements are data). Witnesses and wrong functions: Proofs/Phase7/DequeueWitness.lean (HeavyProofs). As std.Dequeue.noDeadlock for PQueue, every order le. Satisfiable (pqNoDeadlock_sat). Wrong function: the bounded factory hangs (pqNoDeadlock_wrong). Open." },
  { id := "std.PQueue.takerLiveness"
    rows := ["std.PQueue.bounded", "std.PQueue.unbounded", "std.PQueue.PQueueImpl.Ord", "std.PQueue.PQueueImpl.offer", "std.PQueue.PQueueImpl.tryOffer", "std.PQueue.PQueueImpl.take", "std.PQueue.PQueueImpl.tryTake", "std.PQueue.PQueueImpl.size", "std.PQueue.State.empty", "std.PQueueSource.tryTakeN", "std.PQueueSink.tryOfferN"]
    prop := ``Props.Phase7.Dequeue.pqTakerLiveness
    status := .«open»
    note := "Phase 7, track D. Harness Props/Phase7/Dequeue.lean (namespace 124): fibers run scripts, each op in uncancelable(poll => poll(op).map(record)) (QueueSuite pattern), the root cedes and cancels per the plan, cancels or joins, then drains with tryTakeFront (tryTake); no user code (elements are data). Witnesses and wrong functions: Proofs/Phase7/DequeueWitness.lean (HeavyProofs). As std.Dequeue.takerLiveness for PQueue (the take await has no notifyNextTaker, P:119-156), every order le. Satisfiable (pqLive_sat). Wrong function: offer drops (pqLive_wrong). Open." },
  { id := "std.MapRef.seqSpec"
    rows := ["kernel.SyncRef.get", "kernel.SyncRef.access", "kernel.SyncRef.tryModify", "kernel.SyncRef.update", "kernel.SyncRef.modify", "kernel.Ref.getAndUpdate", "kernel.Ref.getAndSet", "kernel.Ref.updateAndGet", "kernel.Ref.lens", "kernel.Ref.LensRef.get", "kernel.Ref.LensRef.set", "kernel.Ref.LensRef.getAndSet", "kernel.Ref.LensRef.update", "kernel.Ref.LensRef.modify", "kernel.Ref.LensRef.tryUpdate", "kernel.Ref.LensRef.tryModify", "kernel.Ref.LensRef.tryModifyState", "kernel.Ref.LensRef.modifyState", "kernel.Ref.LensRef.access", "std.MapRefCompanionPlatform.inScalaConcurrentTrieMap", "std.MapRefCompanionPlatform.ofScalaConcurrentTrieMap", "std.MapRef.apply", "std.MapRef.apply#2", "std.MapRef.ofShardedImmutableMap", "std.MapRef.inShardedImmutableMap", "std.MapRef.fromNonEmptySeqRefs", "std.MapRef.ofSingleImmutableMap", "std.MapRef.inSingleImmutableMap", "std.MapRef.fromSingleImmutableMapRef", "std.MapRef.ConcurrentHashMapImpl.HandleRef.access", "std.MapRef.ConcurrentHashMapImpl.HandleRef.get", "std.MapRef.ConcurrentHashMapImpl.HandleRef.getAndSet", "std.MapRef.ConcurrentHashMapImpl.HandleRef.modify", "std.MapRef.ConcurrentHashMapImpl.HandleRef.modifyState", "std.MapRef.ConcurrentHashMapImpl.HandleRef.set", "std.MapRef.ConcurrentHashMapImpl.HandleRef.tryModify", "std.MapRef.ConcurrentHashMapImpl.HandleRef.tryModifyState", "std.MapRef.ConcurrentHashMapImpl.HandleRef.tryUpdate", "std.MapRef.ConcurrentHashMapImpl.HandleRef.update", "std.MapRef.ConcurrentHashMapImpl.apply", "std.MapRef.fromConcurrentHashMap", "std.MapRef.inConcurrentHashMap", "std.MapRef.ofConcurrentHashMap", "std.MapRef.fromScalaConcurrentMap", "std.MapRef.ScalaConcurrentMapImpl.HandleRef.access", "std.MapRef.ScalaConcurrentMapImpl.HandleRef.get", "std.MapRef.ScalaConcurrentMapImpl.HandleRef.getAndSet", "std.MapRef.ScalaConcurrentMapImpl.HandleRef.modify", "std.MapRef.ScalaConcurrentMapImpl.HandleRef.modifyState", "std.MapRef.ScalaConcurrentMapImpl.HandleRef.set", "std.MapRef.ScalaConcurrentMapImpl.HandleRef.tryModify", "std.MapRef.ScalaConcurrentMapImpl.HandleRef.tryModifyState", "std.MapRef.ScalaConcurrentMapImpl.HandleRef.tryUpdate", "std.MapRef.ScalaConcurrentMapImpl.HandleRef.update", "std.MapRef.ScalaConcurrentMapImpl.apply", "std.MapRef.defaultedRef", "std.MapRef.defaultedMapRef", "std.MapRef.LiftedRefDefaultStorage.get", "std.MapRef.LiftedRefDefaultStorage.set", "std.MapRef.LiftedRefDefaultStorage.access", "std.MapRef.LiftedRefDefaultStorage.tryUpdate", "std.MapRef.LiftedRefDefaultStorage.tryModify", "std.MapRef.LiftedRefDefaultStorage.update", "std.MapRef.LiftedRefDefaultStorage.modify", "std.MapRef.LiftedRefDefaultStorage.tryModifyState", "std.MapRef.LiftedRefDefaultStorage.modifyState", "std.MapRef.mapRefOptionSyntax", "std.MapRef.MapRefOptionOps.unsetKey", "std.MapRef.MapRefOptionOps.setKeyValue", "std.MapRef.MapRefOptionOps.getAndSetKeyValue", "std.MapRef.MapRefOptionOps.updateKeyValueIfSet", "std.MapRef.MapRefOptionOps.modifyKeyValueIfSet", "std.MapRef.MapRefOptionOps.withDefaultValue"]
    prop := ``Props.Phase7.MapRef.mrSeqSpec
    status := .«open»
    note := "Phase 7, batch 7.4, track M. One fiber runs a script of all 17 MapRef operations (Ref methods, MapRefOptionOps, plain and withDefaultValue) on one MapRef from any of the 9 factories (any shard count >= 1, any initial map, any keys) and records each answer (attempt); user functions are a behaviour table (add n, unset, (add n, old), raise); access is followed by its setter, or by a set of the same key to another value and then the setter. Claim: every run that stops ends Succeeded(()) with exactly the trace of seqSpec (Ref.scala:35-150 method docs, access :67-77, MapRef.scala:27 total map, :522-551 option ops and defaults). The factories are twins: one specification for all. Hypothesis: no access whose inner set is on another key (that case is std.MapRef.access.keyIndependent). All scripts in the domain, fuel and PChoice schedules. Satisfiable (MapRefWitness.seq_sat_0..8: a 33-operation script, 40 answers, every factory). Decision 63 battery: all 81 meaningful variants plus variant 151 and three one-sided variants break it (MapRefBattery{A,B}; table in MapRefWitness). Difftest (seeds 131-133, opcount --boost tpl_mr=12.5): 144,000 of 144,000 cases agree, 0 mismatches; every op has at least 54,346 agreeing cases (mrModify; each op above 17,900 per seed); fixed cases 109 of 109. Open. Search (Phase 8 batch 8.2, track G): lake exe mrsmoke 30000 7000000 3000: random factory (f <= 8), shard count 1..3, initial map, scripts of 1..12 random operations (all 17, keys 0..3, plain or withDefaultValue, access with no inner set or a same-key set), one random PChoice schedule each: 25,986 inputs in the domain (4,014 outside: seqSpec none), 0 violations, all runs stopped; wrong function vcode i w (raises/hangs/drops/doubles) of a random operation of the script breaks 4,234 of 5,242 checked runs. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      mrsmoke 30000 11000000: 25,902 in the domain, 0 violations; wrong variants break \
      4,204 of 5,169." },
  { id := "std.MapRef.access.keyIndependent"
    rows := ["kernel.SyncRef.access", "kernel.Ref.LensRef.access", "std.MapRef.apply", "std.MapRef.ofShardedImmutableMap", "std.MapRef.inShardedImmutableMap", "std.MapRef.fromNonEmptySeqRefs", "std.MapRef.ofSingleImmutableMap", "std.MapRef.inSingleImmutableMap", "std.MapRef.fromSingleImmutableMapRef", "std.MapRef.ConcurrentHashMapImpl.HandleRef.access", "std.MapRef.ScalaConcurrentMapImpl.HandleRef.access", "std.MapRef.LiftedRefDefaultStorage.access"]
    prop := ``Props.Phase7.MapRef.mrAccessKeyIndep
    status := .refuted
    thm := some ``Proofs.Phase7.MapRefAccess.mrAccessKeyIndep_refuted
    bug := some "bugs/CE-0130.yaml"
    note := "Phase 7, batch 7.4, track M. std.MapRef.seqSpec for every script, also access(k), then a set of another key k' != k, then the setter: the contents of k did not change, so the setter writes and returns true (Ref.scala:67-77; MapRef.scala:27 'a total map from K to Ref[F, V]'). Refuted: ofSingleImmutableMap, access 0, set key 1, setter Some 42: the lens setter (Ref.scala:454-458) is SyncRef's compareAndSet on the whole map (SyncRef.scala:47-52) and returns false (MapRefAccess.single_breaks, decide +kernel). ofConcurrentHashMap meets it on the same script (chm_meets); ofShardedImmutableMap breaks it with one shard (sharded1_breaks) and meets it with two (sharded2_meets). Reproduced on v3.7.1, series/3.x, series/3.7.x. Deliberate behaviour (PR #2901: 'invalidate the B writes unconditionally'; commit 5d95d65ffa 'Relax LensRef constraints'; PR #4116): CE-0130 is kind doc, a documentation gap and a twin mismatch, not a library bug (review batch 20, C4). The refutation stays: it refutes the statement that the current Scaladoc makes." },
  { id := "std.MapRef.noLostUpdate"
    rows := ["kernel.SyncRef.get", "kernel.SyncRef.tryModify", "kernel.SyncRef.update", "kernel.SyncRef.modify", "kernel.Ref.getAndUpdate", "kernel.Ref.updateAndGet", "kernel.Ref.LensRef.get", "kernel.Ref.LensRef.update", "kernel.Ref.LensRef.modify", "kernel.Ref.LensRef.tryUpdate", "kernel.Ref.LensRef.tryModify", "kernel.Ref.LensRef.tryModifyState", "kernel.Ref.LensRef.modifyState", "std.MapRefCompanionPlatform.inScalaConcurrentTrieMap", "std.MapRefCompanionPlatform.ofScalaConcurrentTrieMap", "std.MapRef.apply", "std.MapRef.apply#2", "std.MapRef.ofShardedImmutableMap", "std.MapRef.inShardedImmutableMap", "std.MapRef.fromNonEmptySeqRefs", "std.MapRef.ofSingleImmutableMap", "std.MapRef.inSingleImmutableMap", "std.MapRef.fromSingleImmutableMapRef", "std.MapRef.ConcurrentHashMapImpl.HandleRef.get", "std.MapRef.ConcurrentHashMapImpl.HandleRef.modify", "std.MapRef.ConcurrentHashMapImpl.HandleRef.modifyState", "std.MapRef.ConcurrentHashMapImpl.HandleRef.tryModify", "std.MapRef.ConcurrentHashMapImpl.HandleRef.tryModifyState", "std.MapRef.ConcurrentHashMapImpl.HandleRef.tryUpdate", "std.MapRef.ConcurrentHashMapImpl.HandleRef.update", "std.MapRef.ConcurrentHashMapImpl.apply", "std.MapRef.fromConcurrentHashMap", "std.MapRef.inConcurrentHashMap", "std.MapRef.ofConcurrentHashMap", "std.MapRef.fromScalaConcurrentMap", "std.MapRef.ScalaConcurrentMapImpl.HandleRef.get", "std.MapRef.ScalaConcurrentMapImpl.HandleRef.modify", "std.MapRef.ScalaConcurrentMapImpl.HandleRef.modifyState", "std.MapRef.ScalaConcurrentMapImpl.HandleRef.tryModify", "std.MapRef.ScalaConcurrentMapImpl.HandleRef.tryModifyState", "std.MapRef.ScalaConcurrentMapImpl.HandleRef.tryUpdate", "std.MapRef.ScalaConcurrentMapImpl.HandleRef.update", "std.MapRef.ScalaConcurrentMapImpl.apply", "std.MapRef.mapRefOptionSyntax", "std.MapRef.MapRefOptionOps.setKeyValue"]
    prop := ``Props.Phase7.MapRef.mrNoLostUpdate
    status := .«open»
    note := "Phase 7, batch 7.4, track M. Any factory (shard count >= 1), key k set to a0; fibers run one increment each (update, modify, tryUpdate, tryModify, getAndUpdate, updateAndGet, modifyState, tryModifyState; the function adds 1 or raises); the parent cancels, joins, cedes; every fiber ends (AllEnded); the root reads key k. Claim on every run that stops (fuel, PChoice schedules with preemption): Succeeded(Some(fin)) with a0 + okJoined <= fin <= a0 + okOps (no lost update: Ref.scala:92-96 update 'If another modification occurs between the time the current value is read and subsequently updated, the modification is retried using the new value'; no double update; a raised function writes nothing; try* may fail under contention, so they count only in the upper bound). Satisfiable (MapRefWitness.nlu_sat_chm, nlu_sat_single: five fibers, a preempting schedule). Wrong function: variant 150 (read and write in two steps) loses an update (MapRefWitness.nlu_split_chm, nlu_split_single). Open. Search (Phase 8 batch 8.2, track G): lake exe mrsmoke 30000 7000000 3000: random factory, shard count 1..3, key 0..3, a0 <= 3, 1..5 increment uses (8 valid operations, raising or not), each fiber joined or canceled (AllEnded by construction) with random cedes and order, one random PChoice schedule each: 30,000 runs, all stopped, 0 violations; wrong function variant 150 breaks 51 of 30,000 runs. \
      Track R (batch 8.3; schedules preempt about 1 in 4 from bits 16-17, review batch 22 C3): \
      mrsmoke 30000 11000000: 0 violations; wrong variant 150 breaks 625 of 30,000 (51 of \
      30,000 with the old schedules)." },
  { id := "core.IO.parTraverseN.workersFinished"
    rows := ["core.IO.parTraverseN", "kernel.GenConcurrent.parTraverseN"]
    prop := ``Props.Phase8.ParTraverseFinalizers.parTraverseNWorkersFinished
    status := .refuted
    thm := some ``Proofs.Phase8.ParTraverseFinalizers.parTraverseNWorkersFinished_refuted
    bug := some "bugs/CE-0142.yaml"
    note := "Phase 8, batch 8.6, track N (twin candidate: parTraverseN_ and the cancel path of \
      parTraverseN wait for every worker; commit a127f71f5b: 'final results don't block on \
      cancelation'). Harness namespace 150: f(a) = (emit Start(a) *> cede^k *> base).onCancel(emit \
      Fin(a)), base = IO{emit Done(a); v}, IO{emit Done(a); throw e}, canceled or never. Claim: \
      when the root completes, count Start(a) <= count Done(a) + count Fin(a) for every input. \
      All n >= 1, inputs, behaviour tables, HashSet orders, PChoice schedules; no hypothesis on f. \
      Refuted 2026-12-15 (CE-0142): n = 2, f(1) = never, f(2) = cede *> raise E3, the default \
      schedule, fuel 150 (decide +kernel): cancelAll completes the result of input 1 with \
      Errored(e) before it cancels that worker (K/GC:160-163), so the root returns Errored(E3) \
      before Fin(1). Reproduced on v3.7.1 and series/3.x (parTraverseN_ waits, parTraverseN \
      does not)." },
  { id := "core.IO.timeoutTo.uncancelableNoFallback"
    rows := ["core.IO.timeoutTo", "core.IO.timeout"]
    prop := ``Props.Phase8.TimeoutUncancelable.timeoutToUncancelableNoFallback
    status := .refuted
    thm := some ``Proofs.Phase8.TimeoutUncancelable.timeoutToUncancelableNoFallback_refuted
    bug := some "bugs/CE-0143.yaml"
    note := "Phase 8, batch 8.7, track N2 (Scaladoc IO.scala:840 'If the source in uncancelable, \
      fallback will never be evaluated'; IO.scala:807 for timeout = timeoutTo with the \
      TimeoutException fallback). Harness namespace 152: Ref 0 = token, fallback = token.set(1) \
      (fallback code = the token handle, so user code cannot name it); source = \
      IO.uncancelable(k), k user code that ignores the poll (constProg) and returns any body. All \
      bodies, all d, all pick schedules; hypotheses HEnv, WellFormed. Refuted 2026-12-15 \
      (CE-0143): body IO.unit, d = 0 (IO.sleep(0) = IO.cede), schedule pick 0, 1, 1, 1, fuel 100 \
      (decide +kernel): the sleep fiber wins, f.cancel hits the source fiber before its first \
      run, execR completes it Canceled (FIB:1386-1389), the fallback runs. Reproduced on v3.7.1 \
      and series/3.x (TestControl 53 of 200 seeds; default runtime 10 of 20,000)." },
  { id := "core.IO.timeoutTo.uncancelableNoFallback.pos"
    rows := ["core.IO.timeoutTo", "core.IO.timeout"]
    prop := ``Props.Phase8.TimeoutUncancelable.timeoutToUncancelableNoFallbackPos
    status := .«open»
    note := "Ordinary inputs of core.IO.timeoutTo.uncancelableNoFallback: the same statement with \
      0 < d. Satisfiable (pos_satisfiable: body IO.sleep(5), d = 1, the timer wins, cancel waits, \
      token 0). Wrong function: a timeoutTo that runs the fallback when the timer wins without \
      f.cancel *> f.join writes the token (wrong_breaks, kernel). tosmoke 200000 0 and 100000 \
      7000000: 225,123 runs with d > 0, 0 violations; the wrong timeoutTo breaks 53,695; d = 0 \
      finds CE-0143 in 2,699 of 74,877. Real library (spikes/timeout-uncancelable/Smoke.scala, \
      TestControl): 17,249 runs with d > 0, 0 violations; wrong timeoutTo breaks 4,144. Limit: \
      model time moves only when nothing is ready (virtual time); with real time a source fiber \
      that waits in a busy pool longer than d can also be canceled before its first run (not \
      observed). Open. Batch 8.8, track N3 (review batch 27 C2: the first form, token 0 only, \
      was HOLLOW: an always-error or never-run-the-source timeoutTo met it): restated with the \
      other half of the Scaladoc, IO.scala:833-835 'will return the source's outcome'. \
      Conclusion: token 0 and SourceOutcome: if the run ends with a root result (done or \
      blocked), the source alone (rootSrc k = IO.ref(0).flatMap(_ => IO.uncancelable(k)), same \
      environment) has a run with the same summary up to the names of runtime objects (resultKey: \
      handle ids in a result value erased; the timeoutTo run allocates two more fibers). Not \
      compared: emitted values, Ref cells and reports (escaped fibers of body can run between the \
      end of the source fiber and the end of the root, only with timeoutTo: an observation-cut \
      artifact), fatal, uncaught and aborted summaries (an escaped fiber's fatal error). \
      Satisfiable: pos_satisfiable'. Wrong functions (kernel, all hypotheses hold with the wrong \
      closure semantics, input body IO.pure(7), d = 1, FIFO): errCall (always error 77), \
      unitCall (never runs the source), neverCall (never returns) break SourceOutcome \
      (errCall_breaks, unitCall_breaks, neverCall_breaks; src7_summary: every run of the source \
      alone ends Succeeded(7), all fuel and pick lists); wrongCall (no f.cancel *> f.join) breaks \
      the token part (wrong_breaks). Smoke: see the track N3 note \
      (raw/project-decisions/2026-12-15-phase8-track-n3-notes.md). Not proven: a proof needs a \
      simulation between the source fiber inside racePair and the source as the root, for every \
      body (any number of fibers, timers), over all pick lists; no lemma of this project covers a \
      body with fibers. A proof would hold for virtual time only (see the limit above); CE-0143 \
      stays the record for the real runtime. Batch 8.9, track N4 (review batch 28 C2: an \
      always-fatal timeoutTo met the statement, SourceOutcome does not compare fatal and uncaught \
      summaries): third conjunct PlainInput env body -> isFatalOrUncaught o.summary = false \
      (PlainInput: the body and every program that user code returns have no fatal Error, no \
      Local and no library closure except the body of IO.never; no user call throws a fatal \
      error). Satisfiable: pos_satisfiable' (pos_plain). Wrong functions (kernel): fatalCall \
      (always throws fatal 78) and uncaughtCall (a Local whose function throws) end fatal / \
      uncaught on a plain input (fatalCall_breaks, uncaughtCall_breaks). tosmoke 200000 0 and \
      100000 7000000: 225,123 plain runs with d > 0, 0 fatal or uncaught; the always-fatal and \
      uncaught timeoutTo break all 225,123. Open." },
  { id := "core.IOLocal.update.errorValue"
    rows := ["core.IOLocal.update", "core.IOLocal.apply", "core.IOLocal.IOLocalImpl.getOrDefault",
      "core.IOLocal.IOLocalImpl.set"]
    prop := ``Props.Phase8.IOLocalThrow.updateErrorValue
    status := .refuted
    thm := some ``Proofs.Phase8.IOLocalThrow.updateErrorValue_refuted
    bug := some "bugs/CE-0144.yaml"
    note := "Phase 8, batch 8.9, track N4 (twin Ref#update, SyncRef.scala:65-72: an exception of f \
      is the error of the IO; invariant: user-code exceptions become Errored, IOFiber.scala:280-286). \
      Mirror Model/IOLocal.lean (namespace 154; IOLocal.scala:152-209, :285, :302-309; Local, \
      IOFiber.scala:1058-1063, no try). Root IOLocal(d).flatMap(k), k = l => l.update(f) (OpK), \
      HEnv = the mirror. All d, pure f (returns w: Succeeded(()); throws non-fatal e: Errored(e)), \
      all fuel and pick lists. Refuted 2026-12-15 (CE-0144): d = 3, f throws UserError(5), FIFO, \
      fuel 100 (decide +kernel): the run stops uncaught UserError(5). Fixed twin fixedOp \
      (get.map(f).flatMap(set)): Errored; wrong functions (always error, never call f, always \
      fatal, always cancel) refuted (wrong_err, wrong_skip, wrong_fatal, wrong_cancel). Difftest: \
      IOLocal parts (tpl_local), see wiki/cats-effect/iolocal-model.md. Reproduced on v3.7.1 and \
      series/3.x (attempt, guarantee, timeout hang)." },
  { id := "core.IOLocal.modify.errorValue"
    rows := ["core.IOLocal.modify", "core.IOLocal.apply", "core.IOLocal.IOLocalImpl.getOrDefault",
      "core.IOLocal.IOLocalImpl.set"]
    prop := ``Props.Phase8.IOLocalThrow.modifyErrorValue
    status := .refuted
    thm := some ``Proofs.Phase8.IOLocalThrow.modifyErrorValue_refuted
    bug := some "bugs/CE-0144.yaml"
    note := "Phase 8, batch 8.9, track N4: the statement of core.IOLocal.update.errorValue for \
      modify (IOLocal.scala:179-183; twin Ref#modify, SyncRef.scala:86-95): f returns (a2, b): \
      Succeeded(b); f throws non-fatal e: Errored(e). Refuted 2026-12-15 (CE-0144) on the same \
      input (uncaught UserError(5)). Fixed twin: Errored; the returning case (f = (7, 8)): \
      Succeeded(8) for the mirror and the twin (kernel runs)." },
  { id := "core.IO.guaranteeCase.unitBracketCase"
    rows := ["core.IO.guaranteeCase", "core.IO.bracketCase"]
    prop := ``Props.Phase8.GuaranteeCaseBracket.guaranteeCaseIsUnitBracketCase
    status := .«open»
    note := "Phase 8, batch 8.6, track N (Scaladoc IO.scala:516-518: io.guaranteeCase(f) <-> \
      IO.unit.bracketCase(_ => io)((_, e) => f(e)), 'This equivalence always holds'). IOEqv of \
      guaranteeCaseIO (IO.scala:523-530) and bracketCaseIO (IO.scala:370-371, IO.bracketFull \
      IO.scala:2023-2064), all LibEnv, io, f; use = _ => io, rel calls f on the outcome; WellFormed \
      of io and of the left side, use and rel user closures (UserFnOK). WellFormed of the right \
      side is never true (the library closure _ => this, decision 58), so it is not a hypothesis. \
      Satisfiable (decision 53): Proofs.Phase8.GuaranteeCaseBracket.\
      guaranteeCaseIsUnitBracketCase_satisfiable; a rel that drops f breaks it (wrongRel_differs). \
      Real library (spikes/guaranteecase-bracket, TestControl, outside cancel): 21,500 pairs equal, \
      0 different; wrong rel detected. Model: lake exe twinsmoke 300 0 3 guaranteeCaseIsUnitBracketCase, exact \
      sets up to 3000 states: 284 equal, 0 different, 16 inconclusive; wrong rel 17 different of 30. Open: needs a simulation proof over \
      Step/SchedP (different closures and step counts)." },
  { id := "core.IO.guarantee.unitBracket"
    rows := ["core.IO.guarantee", "core.IO.bracket"]
    prop := ``Props.Phase8.GuaranteeBracket.guaranteeIsUnitBracket
    status := .«open»
    note := "Phase 8, batch 8.8, track N3, candidate G1 (Scaladoc IO.scala:490: io.guarantee(f) <-> \
      IO.unit.bracket(_ => io)(_ => f), 'This equivalence always holds'; twin of \
      core.IO.guaranteeCase.unitBracketCase). IOEqv (EqvP) of guaranteeIO (IO.scala:496-501) and \
      bracketIO (IO.scala:338-339 -> bracketCase :370-371 -> IO.bracketFull :1826-1830), all \
      LibEnv, io, f; use = _ => io, rel = _ => f (constProg); WellFormed of io, f and the left \
      side; use and rel user closures (UserFnOK). WellFormed of the right side is never true \
      (decision 58), so it is not a hypothesis. Satisfiable (decision 53): \
      Proofs.Phase8.GuaranteeBracket.guaranteeIsUnitBracket_satisfiable (both exact sets \
      {Errored(E2), out [3]}). Wrong functions (kernel): rel = _ => IO.unit (wrongRel_differs) and \
      a guarantee that never runs f (wrongGuarantee_differs) give {Errored(E2), out []}. Smoke: \
      lake exe twinsmoke ... guaranteeIsUnitBracket and spikes/guarantee-bracket (TestControl, \
      outside cancel); counts in the track N3 note \
      (raw/project-decisions/2026-12-15-phase8-track-n3-notes.md). Open: needs a simulation proof \
      over Step/SchedP (different closures and step counts), as the guaranteeCase twin." },
  { id := "core.IODeferred.completeOnceWakesAll"
    rows := ["core.IODeferred.complete", "core.IODeferred.get", "core.IO.deferred"]
    prop := ``Props.Phase8.DeferredOnce.deferredCompleteOnceWakesAll
    status := .«open»
    note := "Phase 8, batch 8.8, track N3, candidate D1 (Scaladoc Deferred.scala:33-41 and \
      DeferredSink#complete :246-249: completed exactly once; complete on an empty Deferred sets \
      a, notifies any and all readers blocked on get, returns true; on a completed one returns \
      false; get returns the content). IODeferred mirror: the runtime closures deferredDefer .. \
      deferredComplete (Model/Step.lean, IODeferred.scala:21-80), difftest ops deferredNew, \
      deferredGet, deferredComplete (Phase 6; difftest/cases/deferred.jsonl kills the \
      two-waiters mutant). Harness namespace 153 (no user code; the values are data): one \
      Deferred, a script of getter (optionally canceled by the root after all starts) and \
      completer v actions, each in a started fiber, then the root cancels the flagged getters \
      and joins all in script order. Claim for every DEnv environment, every script with a \
      completer, all fuel and pick lists: Succeeded(()) (no get waits forever: no lost \
      wake-up), exactly one complete returns true, every get returns the winner's value. \
      Satisfiable: Proofs.Phase8.DeferredOnce.deferredOnce_satisfiable (FIFO, a get that waits \
      and is woken, a canceled getter, a losing complete). Wrong functions (kernel; DEnv' holds \
      for each): getNever (lost wake-up: blocked), completeTrue (two winners), getZero (value \
      without a winner): getNever_breaks, completeTrue_breaks, getZero_breaks. Smoke: lake exe \
      dsmoke; real library (spikes/deferred-once: IODeferred and the AsyncDeferred twin, \
      TestControl and the default runtime); counts in the track N3 note \
      (raw/project-decisions/2026-12-15-phase8-track-n3-notes.md). The AsyncDeferred twin \
      (Deferred.scala:90-190) has no Lean mirror (real-library check only). Open: a proof needs \
      a MultiFiber.Spec instance for a script of any length (start, cancel, join protocol and \
      the Deferred callback list)." },
  { id := "kernel.Resource.allocated.releaseOnError"
    rows := ["kernel.Resource.allocated", "kernel.Resource.allocatedCase", "kernel.Resource.make",
      "kernel.Resource.flatMap"]
    prop := ``Props.Phase8.ResourceThrow.allocatedReleasesOnError
    status := .refuted
    thm := some ``Proofs.Phase8.ResourceThrow.allocatedReleasesOnError_refuted
    bug := some "bugs/CE-0145.yaml"
    note := "Phase 8, batch 8.10, track N5 (Scaladoc of allocated, Resource.scala:533-549: 'If the \
      outer F fails or is interrupted, allocated guarantees that the finalizers will be called'; \
      twin fold/use, Resource.scala:156-196, which calls head(a) inside F.bracketFull; \
      MonadCancel.scala:451-452). Mirrors Model/Resource.lean (allocatedCase, Clo.allocK: \
      Resource.scala:485-513) and Model/ResourceUse.lean (allocatedIO, Resource.scala:550-552). \
      Resource make(acquire)(release).flatMap(f), root allocated; all REnv with acquire = \
      IO.pure(v) and release(v) = IO.delay(g), g emits t (EmitRelease); all fuel and pick lists: \
      f returns Resource.pure(w): Succeeded((w, _)) and no output; f throws non-fatal e: \
      Errored(e) and output [t]. Refuted 2026-12-15 (CE-0145): f throws UserError(5), FIFO, fuel \
      100 (decide +kernel): Errored(UserError(5)), no output (head(b) runs before onCancel/onError \
      exist, Resource.scala:507-510). Fixed twin (PR #4630, allocatedCaseFixed): both cases hold \
      on the witness (fixed_throw_run, fixed_ret_run); mirror returning case holds \
      (mirror_ret_run); wrong functions (always error, always cancel, never call f) refuted. \
      Difftest: rThrow node (rFlatMap.k), tpl_resThrow; see wiki/cats-effect/resource-use-both-model.md. \
      Reproduced on v3.7.1 and series/3.x (allocated, map, Resource#attempt, Hotswap#swap); not \
      on series/3.7.x (PR #4630)." },
  { id := "kernel.Resource.guaranteeCase.releaseOnFinError"
    rows := ["kernel.Resource.guaranteeCase", "kernel.ResourceMonadCancel.guaranteeCase",
      "kernel.Resource.applyFull", "kernel.Resource.use_"]
    prop := ``Props.Phase8.ResourceGuaranteeCase.guaranteeCaseReleasesOnFinError
    status := .refuted
    thm := some ``Proofs.Phase8.ResourceGuaranteeCase.guaranteeCaseReleasesOnFinError_refuted
    bug := some "bugs/CE-0146.yaml"
    note := "Phase 8, batch 8.11, track N6 (CE-0145 follow-up; twin: the handler of \
      Resource.scala:599-601 releases when fin returns Resource.raiseError(e), not when fin throws; \
      invariant: use releases on error, Resource.scala:198-199). Mirrors \
      Model/ResourceGuarantee.lean (GLam.alloc, pfCall: Resource.scala:593-608) over \
      Bracket.guaranteeCaseIO (IO.scala:523-530) and ResourceUse (allocatedCase, use_). Resource \
      make(acquire)(release).guaranteeCase(fin), root use_; all REnv with acquire = IO.pure(v), \
      release(v) = IO.delay(g), g emits t (EmitRelease), fin(Canceled) = Resource.unit; all fuel \
      and pick lists: fin(Succeeded) = Resource.unit: Succeeded(()) and output [t]; fin(Succeeded) \
      throws non-fatal e: Errored(e) and output [t]. Refuted 2026-12-15 (CE-0146): fin throws \
      UserError(5) for Succeeded, FIFO, fuel 200 (decide +kernel): Errored(UserError(5)), no output \
      (fin(...).use_ is the receiver of handleErrorWith, Resource.scala:599). Mirror returning \
      case and raiseError twin hold (mirror_ret_run, mirror_raise_run); fixed twin \
      (F.unit >> fin(...).use_, GLam.allocFixed) meets both cases (fixed_throw_run, \
      fixed_ret_run); wrong functions (always error, always cancel, never call fin) refuted. \
      Difftest: rGuaranteeCase node; see wiki/cats-effect/resource-use-both-model.md. Reproduced \
      on v3.7.1, series/3.x and series/3.7.x (use_, allocated, MonadCancel[Resource])." }
]

end CatsEffectInLean
