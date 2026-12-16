import Lean
import CatsEffectInLean.Proofs.Phase8.QueueFam2

/-!
# Root chains with the facts that the coupling invariant needs (track Q6, batch 8.11)

The coupling proof (`QueueConcSpec.lean`) keeps a paused fiber as a position on a family
chain. A position is an anonymous family (`FamChain.OnF`), so every fact that the proof needs
about a position must be part of the family predicate `Tr`. Two predicates of track Q5 are too
weak for this:

* `TrA` (root before the fork): the heap is not in the frame. A preemption appends the root to
  the ready list of that heap, so the proof must know that the ready list of every position is
  empty, and that no invariant is broken (`TrA0`).
* `TrP` (root after the child is done): the fiber table is constant along the chain. A
  preemption writes the paused root entry into the table (`Sched.finish`), so after the resume
  the table differs from the family's table. The new frame `DFr` has the root's table entry
  (`g`) as a field, as `AFr` and `RFr` have; the child's entry is a parameter (the child is done
  and never changes). `TrD` also gives the `broken` and `timers` fields of each position.

This module restates the root start chains with `TrA0` and the root chains after the child is
done with `TrD`; it adds the drain end of a `Synchronous` queue (`s_dr_none_D`).
-/

namespace CatsEffectInLean.Proofs.Phase8.QueueFam3

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Proofs.Phase8.MChain CatsEffectInLean.Proofs.Phase8.MSymRun
open CatsEffectInLean.Proofs.Phase8.SeqEnv CatsEffectInLean.Proofs.Phase8.QueueChild
open CatsEffectInLean.Proofs.Phase8.FamChain CatsEffectInLean.Proofs.Phase8.FamSymRun
open CatsEffectInLean.Proofs.Phase8.QueueFam CatsEffectInLean.Proofs.Phase8.QueueFam2
open CatsEffectInLean.Std
open CatsEffectInLean.Proofs.Phase8.QueueDec (DecQ DecS)
open CatsEffectInLean.Proofs.Phase8.SingleFiber (LState)

set_option autoImplicit false
set_option maxRecDepth 20000

/-! ## Frames -/

section
variable {M : Type}

/-- A transparent root family before the fork, with an empty ready list and no broken
invariant at every frame. -/
def TrA0 (F : AFr M → LState M) : Prop :=
  TrA F ∧ ∀ w, (F w).1.heap.ready = [] ∧ (F w).1.heap.broken = none

/-- The frame of the root after the child is done: resume tag, the root's table entry, heap
(only its ready list is shared). -/
structure DFr (M : Type) where
  rt : ResumeTag
  g : Fiber M
  H : Heap

/-- The state `s` with the shared part of the frame `φ`. -/
def setD (s : LState M) (φ : DFr M) : LState M :=
  ({ fib := { s.1.fib with resumeTag := φ.rt }, heap := { s.1.heap with ready := φ.H.ready },
     fibers := s.1.fibers.set 0 φ.g }, s.2)

/-- A transparent root family after the child is done (child entry `c`); `broken` and `timers`
are the frame's, and the fiber table is `[g, c]`. -/
def TrD (c : Fiber M) (F : DFr M → LState M) : Prop :=
  (∀ φ φ' : DFr M, F ⟨φ'.rt, φ'.g, { φ.H with ready := φ'.H.ready }⟩ = setD (F φ) φ') ∧ EntryOK 0 F ∧
    ∀ φ, (F φ).1.heap.broken = φ.H.broken ∧ (F φ).1.heap.timers = φ.H.timers ∧ (F φ).1.fibers = [φ.g, c]

end

abbrev FA0 := FChain {} counterMaskModel (envOfG qG) (TrA0 (M := CounterMask)) (fun _ : AFr CounterMask => True)
abbrev FD (c : Fiber CounterMask) (P : DFr CounterMask → Prop) :=
  FChain {} counterMaskModel (envOfG qG) (TrD c) P

/-! ## Root start (frame `AFr`, predicate `TrA0`) -/

theorem root_init_boundedConc_A0 (cap : Nat)
    (hc : ¬ (QueueConcurrent.Kind.bounded == QueueConcurrent.Kind.bounded && cap == 0) = true) (s : List Op) :
    FA0 (fun w => QueueSegs.rootStart w.rt w.g (rootIO (.boundedConc cap) [s] [] (.join [0])))
      (fun w => QueueSegs.jStart (QueueConcurrent.objId .bounded cap 0) w.rt w.g (s.map Op.toVal) (stQ [] 0)) := by
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold QueueSegs.rootStart rootIO; fsym_run_q 4
  case e => funext w; cases s <;> rfl

theorem root_init_unboundedConc_A0 (s : List Op) :
    FA0 (fun w => QueueSegs.rootStart w.rt w.g (rootIO .unboundedConc [s] [] (.join [0])))
      (fun w => QueueSegs.jStart (QueueConcurrent.objId .bounded QueueFactory.intMax 0) w.rt w.g (s.map Op.toVal) (stQ [] 0)) := by
  have hc : ¬ (QueueConcurrent.Kind.bounded == QueueConcurrent.Kind.bounded && QueueFactory.intMax == 0) = true := by
    simp [QueueFactory.intMax]
  have h := root_init_boundedConc_A0 QueueFactory.intMax hc s
  simp only [rootIO, QueueFactory.newIO] at h ⊢
  exact h

theorem root_init_droppingConc_A0 (cap : Nat) (s : List Op) :
    FA0 (fun w => QueueSegs.rootStart w.rt w.g (rootIO (.droppingConc cap) [s] [] (.join [0])))
      (fun w => QueueSegs.jStart (QueueConcurrent.objId .dropping cap 0) w.rt w.g (s.map Op.toVal) (stQ [] 0)) := by
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold QueueSegs.rootStart rootIO; fsym_run_q 4
  case e => funext w; cases s <;> rfl

theorem root_init_circular_A0 (cap : Nat) (s : List Op) :
    FA0 (fun w => QueueSegs.rootStart w.rt w.g (rootIO (.circular cap) [s] [] (.join [0])))
      (fun w => QueueSegs.jStart (QueueConcurrent.objId .circular cap 0) w.rt w.g (s.map Op.toVal) (stQ [] 0)) := by
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold QueueSegs.rootStart rootIO; fsym_run_q 4
  case e => funext w; cases s <;> rfl

theorem root_init_synchronous_A0 (s : List Op) :
    FA0 (fun w => QueueSegs.rootStart w.rt w.g (rootIO .synchronous [s] [] (.join [0])))
      (fun w => QueueSegs.jStart (QueueConcurrent.syncObjId 0) w.rt w.g (s.map Op.toVal) sv0) := by
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold QueueSegs.rootStart rootIO; fsym_run_q 4
  case e => funext w; cases s <;> rfl

/-! ## Root after the child is done (frame `DFr`, predicate `TrD`)

The child entry `c` is a parameter: the child never runs again. -/

open CatsEffectInLean.Proofs.Phase8.QueueSegs (jp4 jp7 cellRes rootUnc osJ)
open CatsEffectInLean.Proofs.Phase8.JoinRoot (rootF jn cn)

/-- The root at `joinNext` (child done). -/
def j0D (o : Nat) (c : Fiber CounterMask) : DFr CounterMask → LS :=
  fun φ => ({ fib := rootF φ.rt, heap := φ.H, fibers := [φ.g, c] },
    .flatMap (.pure .unit) (QH.joinNext o (listV [.fiber 1]) (listV [.nat 0])).fn)

/-- The root at `joinNext` on the empty join list. -/
def jnD (o : Nat) (c : Fiber CounterMask) : DFr CounterMask → LS := fun φ => jn o φ.rt φ.H [φ.g, c]

/-- The root at `cancelNext` on the empty cancel list. -/
def cnD (o : Nat) (c : Fiber CounterMask) : DFr CounterMask → LS := fun φ => cn o φ.rt φ.H [φ.g, c]

/-- The root in the drain loop with the queue state value `sv` in cell 0. -/
def drD (o : Nat) (sv : Val) (c : Fiber CounterMask) : DFr CounterMask → LS :=
  fun φ => QueueSegs.dr o φ.rt { φ.H with refs := [sv] } [φ.g, c]

/-- The frame with a new heap. -/
def reD (φ : DFr CounterMask) (H : Heap) : DFr CounterMask := ⟨φ.rt, φ.g, H⟩

theorem j0_done_D (o : Nat) (c : Fiber CounterMask) (oc : Outcome) :
    FD { c with outcome := some oc } (fun _ => True) (j0D o { c with outcome := some oc })
      (fun φ => jnD o { c with outcome := some oc } (reD φ (QueueSegs.hJoined φ.H oc.toVal))) := by
  unfold j0D jnD reD jn rootF QueueSegs.hJoined
  fsym_run 4

theorem jp4_done_D (o ci : Nat) (c : Fiber CounterMask) (oc : Outcome) :
    FD { c with outcome := some oc } (fun _ => True) (fun φ => jp4 o φ.rt φ.H [φ.g, { c with outcome := some oc }] ci)
      (fun φ => jnD o { c with outcome := some oc } (reD φ (QueueSegs.hJoined φ.H oc.toVal))) := by
  unfold jp4 jnD reD jn rootUnc rootF osJ QueueSegs.hJoined
  fsym_run 12

theorem jp7_res_D (o ci hd : Nat) (c : Fiber CounterMask) :
    FD c (fun φ => φ.H.conts[ci]? = some cellRes) (fun φ => jp7 o φ.rt φ.H [φ.g, c] ci hd)
      (fun φ => jnD o c (reD φ (QueueSegs.hJoined φ.H (Val.ocSucceeded .unit)))) := by
  unfold jp7 jnD reD jn rootUnc rootF osJ QueueSegs.hJoined
  unfold cellRes
  fsym_run 16

theorem jn_cn_D (o : Nat) (c : Fiber CounterMask) (oc : Outcome) :
    FD { c with outcome := some oc } (fun _ => True) (jnD o { c with outcome := some oc }) (cnD o { c with outcome := some oc }) := by
  unfold jnD cnD jn cn rootF
  fsym_run 4

theorem cn_dr_D (o : Nat) (c : Fiber CounterMask) :
    FD c (fun _ => True) (cnD o c) (fun φ => QueueSegs.dr o φ.rt φ.H [φ.g, c]) := by
  unfold cnD cn QueueSegs.dr rootF
  fsym_run 2

theorem dr_some_aux_D (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : DecQ o k cap 0)
    (c : Fiber CounterMask) (a : Val) (q : List Val) (m : Nat) (sv : Val)
    (hs : QueueConcurrent.St.ofVal? sv = some { queue := a :: q, size := m + 1, takers := [], offerers := [] }) :
    FD c (fun _ => True) (drD o sv c)
      (fun φ => drD o (stQ q m) c (reD φ { φ.H with out := ev evDrained 0 a :: φ.H.out })) := by
  obtain ⟨ho, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold drD QueueSegs.dr rootF; fsym_run_q 4
  case e => funext φ; unfold drD reD QueueSegs.dr drainIO QueueFactory.tryTakeIO; rw [hf]; rfl

theorem dr_some_D (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : DecQ o k cap 0)
    (c : Fiber CounterMask) (a : Val) (q : List Val) (m : Nat) :
    FD c (fun _ => True) (drD o (stQ (a :: q) (m + 1)) c)
      (fun φ => drD o (stQ q m) c (reD φ { φ.H with out := ev evDrained 0 a :: φ.H.out })) :=
  dr_some_aux_D o k cap hq c a q m _ (st_ofVal_stQ (a :: q) (m + 1))

theorem dr_none_D (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : DecQ o k cap 0)
    (c : Fiber CounterMask) (n : Nat) :
    FD c (fun _ => True) (drD o (stQ [] n) c)
      (fun φ => rootEnd { φ.H with refs := [stQ [] n], trace := .outcomeCb .root (.succeeded .unit) :: φ.H.trace }
        [φ.g, c]) := by
  obtain ⟨ho, hf⟩ := hq
  unfold drD QueueSegs.dr rootF stQ rootEnd QueueSegs.rootDone
  fsym_run_q 14

/-- The drain of a `Synchronous` queue: `tryTake` on the empty sync state is `None`
(`Q:347-353`), so the root ends at once. -/
theorem s_dr_none_D (o : Nat) (hq : DecS o 0) (c : Fiber CounterMask) :
    FD c (fun _ => True) (drD o sv0 c)
      (fun φ => rootEnd { φ.H with refs := [sv0], trace := .outcomeCb .root (.succeeded .unit) :: φ.H.trace }
        [φ.g, c]) := by
  obtain ⟨ho, hf⟩ := hq
  unfold drD QueueSegs.dr rootF sv0 QueueConcurrent.SSt.empty QueueConcurrent.SSt.toVal rootEnd QueueSegs.rootDone
  fsym_run_q 20

/-! ## Single steps as `MStep` facts

The coupling proof takes these steps one at a time (the branch of the step depends on the other
fiber), so it needs them as `MStep` facts, not as one-step chains. Same symbolic step as the
chains of `QueueFam2.lean` (`end_none_F`, `end_init_F`, `end_wait_F`, `j0_jp1_F`, ...). -/

open CatsEffectInLean.Proofs.Phase8.MultiFiber (MStep)
open CatsEffectInLean.Proofs.Phase8.QueueSegs (jp1 jp2 jp3 jp5 jp6 jp8 cell0 cellWait)

abbrev MS (s t : LS) : Prop := MStep {} counterMaskModel (envOfG qG) s t

theorem end_none_M (o : Nat) (sv : Val) (rt : ResumeTag) (fs : List (Fiber CounterMask)) (H : Heap) :
    MS (cBV o sv [] ⟨rt, [], fs, H⟩) (doneF sv H fs) := by
  unfold cBV childF doneF QueueSegs.childDone
  fsym_step

theorem end_init_M (o : Nat) (sv : Val) (hd j : Nat) (rt : ResumeTag) (fs : List (Fiber CounterMask)) (H : Heap)
    (hj : H.conts[j]? = some QueueSegs.cellInit) :
    MS (cBV o sv [] ⟨rt, [(hd + 1, .join j)], fs, H⟩)
      (doneF sv { H with trace := QueueSegs.trJoin H j, conts := H.conts.set j QueueSegs.cellRes } fs) := by
  unfold cBV childF doneF QueueSegs.childDone QueueSegs.trJoin QueueSegs.cellRes
  unfold QueueSegs.cellInit at hj
  fsym_step

theorem end_wait_M (o o' : Nat) (sv : Val) (hd j hd' : Nat) (rt rt' : ResumeTag) (c : Fiber CounterMask) (H : Heap)
    (hj : H.conts[j]? = some cellWait) :
    MS (cBV o sv [] ⟨rt, [(hd + 1, .join j)], [QueueSegs.rootWaitG o' rt' j hd', c], H⟩)
      (doneF sv { H with trace := QueueSegs.trJoin H j, conts := H.conts.set j QueueSegs.cellRes,
                         ready := H.ready ++ [.fiber 0] }
        [rootWokenG o' rt' j hd' (Val.ocSucceeded .unit), c]) := by
  unfold cBV childF doneF QueueSegs.childDone QueueSegs.trJoin QueueSegs.cellRes rootWokenG QueueSegs.rootWaitG
  unfold cellWait at hj
  fsym_step

theorem j0_jp1_M (o : Nat) (rt : ResumeTag) (g c : Fiber CounterMask) (H : Heap) (hc : c.outcome = none) :
    MS (j0R o ⟨rt, g, c, H⟩) (jp1 o rt H [g, c]) := by
  have e : c = { c with outcome := none } := by cases c; simp_all
  rw [e]
  clear e hc
  unfold j0R jp1 rootF
  fsym_step

theorem jp1_jp2_M (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) :
    MS (jp1 o rt H fs) (jp2 o rt H fs) := by
  unfold jp1 jp2 rootF osJ
  fsym_step

theorem jp2_jp3_M (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) :
    MS (jp2 o rt H fs) (jp3 o rt { H with conts := H.conts ++ [cell0] } fs H.conts.length) := by
  unfold jp2 jp3 rootF osJ cell0
  fsym_step

theorem jp3_jp4_M (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) (ci : Nat) :
    MS (jp3 o rt H fs ci) (jp4 o rt H fs ci) := by
  unfold jp3 jp4 rootUnc rootF osJ
  fsym_step

theorem jp4_jp5_M (o : Nat) (rt : ResumeTag) (H : Heap) (g c : Fiber CounterMask) (ci : Nat) (hc : c.outcome = none) :
    MS (jp4 o rt H [g, c] ci)
      (jp5 o rt { H with handles := H.handles + 1 } [g, { c with callbacks := (H.handles, .join ci) :: c.callbacks }]
        ci H.handles) := by
  have e : c = { c with outcome := none } := by cases c; simp_all
  rw [e]
  clear e hc
  unfold jp4 jp5 rootUnc rootF osJ
  fsym_step

theorem jp5_jp6_M (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) (ci hd : Nat) :
    MS (jp5 o rt H fs ci hd) (jp6 o rt H fs ci hd) := by
  unfold jp5 jp6 rootUnc rootF osJ
  fsym_step

theorem jp6_jp7_M (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) (ci hd : Nat) :
    MS (jp6 o rt H fs ci hd) (jp7 o rt H fs ci hd) := by
  unfold jp6 jp7 rootUnc rootF osJ
  fsym_step

theorem jp7_jp8_M (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) (ci hd : Nat)
    (hc : H.conts[ci]? = some cell0) :
    MS (jp7 o rt H fs ci hd) (jp8 o rt H fs ci hd) := by
  unfold jp7 jp8 rootUnc rootF osJ QueueSegs.rootWaitG cellWait
  unfold cell0 at hc
  fsym_step

end CatsEffectInLean.Proofs.Phase8.QueueFam3
