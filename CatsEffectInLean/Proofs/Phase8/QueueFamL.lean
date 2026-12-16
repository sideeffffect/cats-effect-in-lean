import Lean
import CatsEffectInLean.Proofs.Phase8.QueueFam3

/-!
# Child and root families with a list of queue cells (track Q7, batch 8.12)

The `Concurrent` families of `QueueFam.lean` .. `QueueFam3.lean` keep the queue state in one
cell (`refs := [sv]`). An `Async` queue has three cells (`BoundedAsyncQueue`,
`DroppingAsyncQueue`: buffer, takers, offerers) or two (`UnboundedAsyncQueue`: buffer, takers).
This module states the same families and the same steps with the list of cells `rs`
(`refs := rs`). The one-cell forms are the special case `rs = [sv]`: each one-cell family is
definitionally equal to its list form, so the `Concurrent` chains fit the list forms as they are.
-/

namespace CatsEffectInLean.Proofs.Phase8.QueueFamL

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Proofs.Phase8.MChain CatsEffectInLean.Proofs.Phase8.MSymRun
open CatsEffectInLean.Proofs.Phase8.SeqEnv CatsEffectInLean.Proofs.Phase8.QueueChild
open CatsEffectInLean.Proofs.Phase8.FamChain CatsEffectInLean.Proofs.Phase8.FamSymRun
open CatsEffectInLean.Proofs.Phase8.QueueFam CatsEffectInLean.Proofs.Phase8.QueueFam2
open CatsEffectInLean.Proofs.Phase8.QueueFam3
open CatsEffectInLean.Proofs.Phase8.QueueSegs (cellWait)
open CatsEffectInLean.Std

set_option autoImplicit false
set_option maxRecDepth 20000

/-- The child at a script boundary with the queue cells `rs`. -/
def cBL (o : Nat) (rs : List Val) (s : List Val) : CFr CounterMask → LS :=
  fun φ => ({ fib := childF φ.rt φ.cbs, heap := { φ.H with refs := rs }, fibers := φ.fs }, scriptIO o 0 s)

theorem cBV_eq (o : Nat) (sv : Val) (s : List Val) : cBV o sv s = cBL o [sv] s := rfl

theorem cBL_trC (o : Nat) (rs : List Val) (s : List Val) : TrC (cBL o rs s) :=
  ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- The child at `IO.cede` of a `cede` op. -/
def cedeL (o : Nat) (rs : List Val) (rest : List Val) : CFr CounterMask → LS :=
  fun φ => QueueSegs.cedeAt o φ.rt φ.cbs φ.fs { φ.H with refs := rs } rest

theorem cedeL_trC (o : Nat) (rs : List Val) (rest : List Val) : TrC (cedeL o rs rest) :=
  ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

theorem cedeL_F (o : Nat) (rs : List Val) (rest : List Val) :
    FC (fun _ => True) (cBL o rs (Op.toVal .cede :: rest)) (cedeL o rs rest) := by
  unfold cBL cedeL QueueSegs.cedeAt childF
  fsym_run_q 1

/-- The child after `done(Succeeded(()))` with heap `H`. -/
def doneL (rs : List Val) (H : Heap) (fs : List (Fiber CounterMask)) : LS :=
  ({ fib := QueueSegs.childDone, heap := { H with refs := rs }, fibers := fs }, .endFiber)

theorem end_none_L (o : Nat) (rs : List Val) (rt : ResumeTag) (fs : List (Fiber CounterMask)) (H : Heap) :
    MS (cBL o rs [] ⟨rt, [], fs, H⟩) (doneL rs H fs) := by
  unfold cBL childF doneL QueueSegs.childDone
  fsym_step

theorem end_init_L (o : Nat) (rs : List Val) (hd j : Nat) (rt : ResumeTag) (fs : List (Fiber CounterMask)) (H : Heap)
    (hj : H.conts[j]? = some QueueSegs.cellInit) :
    MS (cBL o rs [] ⟨rt, [(hd + 1, .join j)], fs, H⟩)
      (doneL rs { H with trace := QueueSegs.trJoin H j, conts := H.conts.set j QueueSegs.cellRes } fs) := by
  unfold cBL childF doneL QueueSegs.childDone QueueSegs.trJoin QueueSegs.cellRes
  unfold QueueSegs.cellInit at hj
  fsym_step

theorem end_wait_L (o o' : Nat) (rs : List Val) (hd j hd' : Nat) (rt rt' : ResumeTag) (c : Fiber CounterMask)
    (H : Heap) (hj : H.conts[j]? = some cellWait) :
    MS (cBL o rs [] ⟨rt, [(hd + 1, .join j)], [QueueSegs.rootWaitG o' rt' j hd', c], H⟩)
      (doneL rs { H with trace := QueueSegs.trJoin H j, conts := H.conts.set j QueueSegs.cellRes,
                         ready := H.ready ++ [.fiber 0] }
        [rootWokenG o' rt' j hd' (Val.ocSucceeded .unit), c]) := by
  unfold cBL childF doneL QueueSegs.childDone QueueSegs.trJoin QueueSegs.cellRes rootWokenG QueueSegs.rootWaitG
  unfold cellWait at hj
  fsym_step

/-- The root in the drain loop with the queue cells `rs`. -/
def drL (o : Nat) (rs : List Val) (c : Fiber CounterMask) : DFr CounterMask → LS :=
  fun φ => QueueSegs.dr o φ.rt { φ.H with refs := rs } [φ.g, c]

theorem drD_eq (o : Nat) (sv : Val) (c : Fiber CounterMask) : drD o sv c = drL o [sv] c := rfl

/-- The end of the root's start with the queue cells `rs`. -/
def jStartL (o : Nat) (rt : ResumeTag) (g : Fiber CounterMask) (ss : List Val) (rs : List Val) :
    SingleFiber.LState CounterMask :=
  JoinRoot.j0 o rt g (QueueSegs.childNew o ss []) { refs := rs, ready := [.fiber 1] }

theorem jStartL_of_jStart (o : Nat) (rt : ResumeTag) (g : Fiber CounterMask) (ss : List Val) (r0 : Val) :
    QueueSegs.jStart o rt g ss r0 = jStartL o rt g ss [r0] := rfl

/-- `run()` of the new child entry (`execR`) at any frame whose cells are `rs`. -/
theorem childNew_resume_L (o : Nat) (ss : List Val) (cbs : List (Nat × OutcomeCb)) (H : Heap)
    (fs : List (Fiber CounterMask)) (rs : List Val) (hr : H.refs = rs) :
    resume {} counterMaskModel (envOfG qG) { fib := QueueSegs.childNew o ss cbs, heap := H, fibers := fs } =
      .continue ⟨(cBL o rs ss ⟨.execR, cbs, fs, H⟩).1, (cBL o rs ss ⟨.execR, cbs, fs, H⟩).2, 512, 1024, false⟩ := by
  have e : H = { H with refs := rs } := by cases H; simp_all
  rw [e]
  rfl

end CatsEffectInLean.Proofs.Phase8.QueueFamL
