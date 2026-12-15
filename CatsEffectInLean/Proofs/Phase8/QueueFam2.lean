import Lean
import CatsEffectInLean.Proofs.Phase8.QueueFam

/-!
# More segments of the Queue harness as family chains (track Q5, batch 8.10)

Track Q4 (`QueueFam.lean`) put the child's non-blocking ops, the blocking `take` / `offer`
(cut at the allocations) and the root join `jp1` → `jp8` in frame form. This module adds the
remaining segments (raw note `2026-12-15-phase8-track-q4-notes.md`, gap item 1):

* child (frame `CFr`): `cede`, the `Synchronous` ops, the end of the script (`done` with no
  callback, with the join cell `initial`, with the root waiting);
* root while the child is live (frame `RFr`): `j0` → `jp1`, and the cuts of `jpB_F` at the
  child-sensitive steps;
* root after the child is done (frame `PFr`): the done-during-join paths, the drain loop;
* root before the child exists (frame `AFr`): the root start up to the fork.
-/


namespace CatsEffectInLean.Proofs.Phase8.QueueFam2.Tac

open Lean Elab Tactic Meta
open CatsEffectInLean.Model
open CatsEffectInLean.Proofs.Phase8.SeqEnv CatsEffectInLean.Proofs.Phase8.MSymRun
open CatsEffectInLean.Proofs.Phase8.FamSymRun
open CatsEffectInLean.Proofs.Phase8.MultiFiber (MStep)

/-- `fsym_step`: prove a goal `MStep cfg mm (envOfG qG) s t` by one symbolic step of `s` (the
queue profile with the queue codec; hypotheses of the goal rewrite stuck subterms). -/
def fsymStepTac : TacticM Unit := do
  let goal ← getMainGoal
  let ty ← whnfR (← instantiateMVars (← goal.getType))
  unless ty.isAppOfArity ``MStep 6 do throwError "fsym_step: goal is not MStep: {ty}"
  let args := ty.getAppArgs
  let cfg := args[1]!
  let mm := args[2]!
  let env := args[3]!
  let s := args[4]!
  let t := args[5]!
  let prof := queueProfileQ'
  let pf ← goal.withContext do
    let hyps ← ctxHyps
    withSymCtx prof env hyps fun c sv => do
      let sub (e : Expr) : Expr := e.replace fun x => if x == prof.goE then some sv.G else none
      let (s', pf) ← symStep c cfg mm sv.envG (sub s) 0
      unless ← isDefEq s' (sub t) do
        throwError "fsym_step: the next state is not the target:\n{(← ppExpr s').pretty.take 6000}"
      mkLambdaFVars sv.all pf
  let pf' ← applySymCtx prof pf
  goal.assign (← mkExpectedTypeHint pf' ty)
  replaceMainGoal []

elab "fsym_step" : tactic => fsymStepTac

end CatsEffectInLean.Proofs.Phase8.QueueFam2.Tac

namespace CatsEffectInLean.Proofs.Phase8.QueueFam2

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Proofs.Phase8.MChain CatsEffectInLean.Proofs.Phase8.MSymRun
open CatsEffectInLean.Proofs.Phase8.SeqEnv CatsEffectInLean.Proofs.Phase8.QueueChild
open CatsEffectInLean.Proofs.Phase8.FamChain CatsEffectInLean.Proofs.Phase8.FamSymRun
open CatsEffectInLean.Proofs.Phase8.QueueFam
open CatsEffectInLean.Std
open CatsEffectInLean.Proofs.Phase8.QueueDec (DecQ DecS)

set_option autoImplicit false
set_option maxRecDepth 20000

/-! ## `cede` -/

/-- The child at `IO.cede` of a `cede` op. -/
def cedeF (o : Nat) (sv : Val) (rest : List Val) : CFr CounterMask → LS :=
  fun φ => QueueSegs.cedeAt o φ.rt φ.cbs φ.fs { φ.H with refs := [sv] } rest

theorem cede_F (o : Nat) (sv : Val) (rest : List Val) :
    FC (fun _ => True) (cBV o sv (Op.toVal .cede :: rest)) (cedeF o sv rest) := by
  unfold cBV cedeF QueueSegs.cedeAt childF
  fsym_run_q 1

/-! ## `Synchronous` -/

abbrev sv0 : Val := QueueConcurrent.SSt.empty.toVal

theorem s_tryOffer_F (o : Nat) (hq : DecS o 0) (x : Val) (rest : List Val) :
    FC (fun _ => True) (cBV o sv0 (Op.toVal (.tryOffer x) :: rest))
      (fun φ => cBV o sv0 rest (reH φ (hEv φ.H (ev evTryOffered 0 (.pair x (.bool false)))))) := by
  obtain ⟨ho, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBV childF sv0 QueueConcurrent.SSt.empty QueueConcurrent.SSt.toVal; fsym_run_q 7
  case e => funext φ; cases rest <;> rfl

theorem s_tryTake_F (o : Nat) (hq : DecS o 0) (rest : List Val) :
    FC (fun _ => True) (cBV o sv0 (Op.toVal .tryTake :: rest))
      (fun φ => cBV o sv0 rest (reH φ (hEv φ.H (ev evTryTook 0 .none)))) := by
  obtain ⟨ho, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBV childF sv0 QueueConcurrent.SSt.empty QueueConcurrent.SSt.toVal; fsym_run_q 8
  case e => funext φ; cases rest <;> rfl

theorem s_size_F (o : Nat) (hq : DecS o 0) (rest : List Val) :
    FC (fun _ => True) (cBV o sv0 (Op.toVal .size :: rest))
      (fun φ => cBV o sv0 rest (reH φ (hEv φ.H (ev evSize 0 (.nat 0))))) := by
  obtain ⟨ho, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBV childF sv0 QueueConcurrent.SSt.empty QueueConcurrent.SSt.toVal; fsym_run_q 5
  case e => funext φ; cases rest <;> rfl

/-! ### `Synchronous` `offer` and `take` block: three parts each, cut at the two allocations -/

/-- `Synchronous` `offer x`, after `ioCont` (cont cell `c`). -/
def sOfferB (o : Nat) (_hq : DecS o 0) (x : Val) (rest : List Val) (c : Nat) : CFr CounterMask → LS := by
  fsym_state_c (cBV o sv0 (Op.toVal (.offer x) :: rest)) 13 c

theorem sOfferA_F (o : Nat) (hq : DecS o 0) (x : Val) (rest : List Val) :
    FC (fun _ => True) (cBV o sv0 (Op.toVal (.offer x) :: rest))
      (fun w => sOfferB o hq x rest w.H.conts.length (reH w { w.H with conts := w.H.conts ++ [cellC] })) := by
  obtain ⟨ho, hf⟩ := hq
  unfold cBV childF sv0 QueueConcurrent.SSt.empty QueueConcurrent.SSt.toVal
  fsym_run_q 13

/-- After `deferredReg` (handle `hd`). -/
def sOfferC (o : Nat) (_hq : DecS o 0) (x : Val) (rest : List Val) (c hd : Nat) : CFr CounterMask → LS := by
  fsym_state_h (sOfferB o _hq x rest c) 2 hd

theorem sOfferB_F (o : Nat) (hq : DecS o 0) (x : Val) (rest : List Val) (c : Nat) :
    FC (HasCell c) (sOfferB o hq x rest c)
      (fun w => sOfferC o hq x rest c w.H.handles (reH w { w.H with handles := w.H.handles + 1 })) := by
  unfold sOfferB sOfferC
  fsym_run_q 2

/-- The suspended end state. -/
def sOfferD (o : Nat) (_hq : DecS o 0) (x : Val) (rest : List Val) (c hd : Nat) : CFr CounterMask → LS := by
  fsym_state_pre (sOfferC o _hq x rest c hd) 60 (HasCell c)

theorem sOfferC_F (o : Nat) (hq : DecS o 0) (x : Val) (rest : List Val) (c hd : Nat) :
    FC (HasCell c) (sOfferC o hq x rest c hd) (sOfferD o hq x rest c hd) := by
  unfold sOfferC sOfferD
  fsym_run_q 60

/-- `Synchronous` `take`, after `ioCont` (cont cell `c`). -/
def sTakeB (o : Nat) (_hq : DecS o 0) (rest : List Val) (c : Nat) : CFr CounterMask → LS := by
  fsym_state_c (cBV o sv0 (Op.toVal .take :: rest)) 12 c

theorem sTakeA_F (o : Nat) (hq : DecS o 0) (rest : List Val) :
    FC (fun _ => True) (cBV o sv0 (Op.toVal .take :: rest))
      (fun w => sTakeB o hq rest w.H.conts.length (reH w { w.H with conts := w.H.conts ++ [cellC] })) := by
  obtain ⟨ho, hf⟩ := hq
  unfold cBV childF sv0 QueueConcurrent.SSt.empty QueueConcurrent.SSt.toVal
  fsym_run_q 12

def sTakeC (o : Nat) (_hq : DecS o 0) (rest : List Val) (c hd : Nat) : CFr CounterMask → LS := by
  fsym_state_h (sTakeB o _hq rest c) 2 hd

theorem sTakeB_F (o : Nat) (hq : DecS o 0) (rest : List Val) (c : Nat) :
    FC (HasCell c) (sTakeB o hq rest c)
      (fun w => sTakeC o hq rest c w.H.handles (reH w { w.H with handles := w.H.handles + 1 })) := by
  unfold sTakeB sTakeC
  fsym_run_q 2

def sTakeD (o : Nat) (_hq : DecS o 0) (rest : List Val) (c hd : Nat) : CFr CounterMask → LS := by
  fsym_state_pre (sTakeC o _hq rest c hd) 60 (HasCell c)

theorem sTakeC_F (o : Nat) (hq : DecS o 0) (rest : List Val) (c hd : Nat) :
    FC (HasCell c) (sTakeC o hq rest c hd) (sTakeD o hq rest c hd) := by
  unfold sTakeC sTakeD
  fsym_run_q 60

/-! ## The end of the script -/

/-- The child after `done(Succeeded(()))` with heap `H`. -/
def doneF (sv : Val) (H : Heap) (fs : List (Fiber CounterMask)) : LS :=
  ({ fib := QueueSegs.childDone, heap := { H with refs := [sv] }, fibers := fs }, .endFiber)

theorem cBV_trC (o : Nat) (sv : Val) (s : List Val) : TrC (cBV o sv s) :=
  ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- The end of the script with no callback: one step to `done`. -/
theorem end_none_F (o : Nat) (sv : Val) :
    FC (fun w => w.cbs = []) (cBV o sv []) (fun w => doneF sv w.H w.fs) := by
  refine .step _ _ _ (cBV_trC o sv []) (fun w hw => ?_) (.refl _)
  obtain ⟨rt, cbs, fs, H⟩ := w
  simp only at hw
  subst hw
  unfold cBV childF doneF QueueSegs.childDone
  fsym_step

/-- The end of the script with the root's join callback `(hd + 1, join j)` and the join cell
`initial` (the root has not reached `contGet`): the cell gets the result. -/
theorem end_init_F (o : Nat) (sv : Val) (hd j : Nat) :
    FC (fun w => w.cbs = [(hd + 1, .join j)] ∧ w.H.conts[j]? = some QueueSegs.cellInit) (cBV o sv [])
      (fun w => doneF sv { w.H with trace := QueueSegs.trJoin w.H j, conts := w.H.conts.set j QueueSegs.cellRes } w.fs) := by
  refine .step _ _ _ (cBV_trC o sv []) (fun w hw => ?_) (.refl _)
  obtain ⟨rt, cbs, fs, H⟩ := w
  obtain ⟨hw, hj⟩ := hw
  simp only at hw hj
  subst hw
  unfold cBV childF doneF QueueSegs.childDone QueueSegs.trJoin QueueSegs.cellRes
  unfold QueueSegs.cellInit at hj
  fsym_step

/-- The root entry woken by the join callback (`JoinRoot.rootWoken` with free cell and handle). -/
def rootWokenG (o : Nat) (rt : ResumeTag) (ci hd : Nat) (a : Val) : Fiber CounterMask :=
  let f := QueueSegs.rootWaitG o rt ci hd
  { f with suspended := false, resumeTag := ResumeTag.asyncContinueSuccessfulR, objectState := ObjEntry.val a :: f.objectState }

/-- The end of the script with the root suspended in `contGet` on cell `j`: the callback sets
the result, wakes the root and enqueues it. -/
theorem end_wait_F (o o' : Nat) (sv : Val) (hd j hd' : Nat) (rt' : ResumeTag) (c : Fiber CounterMask) :
    FC (fun w => w.cbs = [(hd + 1, .join j)] ∧ w.H.conts[j]? = some QueueSegs.cellWait ∧
          w.fs = [QueueSegs.rootWaitG o' rt' j hd', c]) (cBV o sv [])
      (fun w => doneF sv { w.H with trace := QueueSegs.trJoin w.H j, conts := w.H.conts.set j QueueSegs.cellRes,
                                    ready := w.H.ready ++ [.fiber 0] }
                  [rootWokenG o' rt' j hd' (Val.ocSucceeded .unit), c]) := by
  refine .step _ _ _ (cBV_trC o sv []) (fun w hw => ?_) (.refl _)
  obtain ⟨rt, cbs, fs, H⟩ := w
  obtain ⟨hw, hj, hf⟩ := hw
  simp only at hw hj hf
  subst hw hf
  unfold cBV childF doneF QueueSegs.childDone QueueSegs.trJoin QueueSegs.cellRes rootWokenG QueueSegs.rootWaitG
  unfold QueueSegs.cellWait at hj
  fsym_step

/-- The cell that the root's `IOCont` allocates is the `initial` cell of `child_end_initial`. -/
theorem cell0_eq_cellInit : QueueSegs.cell0 = QueueSegs.cellInit := rfl

/-- Cells of the two fibers differ (field `fiber`): the child's cells never equal the root's. -/
theorem cellC_ne_root (st : ContState) (h : st.fiber = 0) : cellC ≠ st := by
  intro e; subst e; simp [cellC] at h

/-! ## Root while the child is live (frame `RFr`)

The root's steps read the child at three places: `joinNext` (`j0`: the child's outcome),
`joinReg` (`jpX`: the outcome), `contGet` (`jp7`: the join cell). Each chain below starts at one
of these places or has no precondition, so a child step between two root steps never makes a
precondition false in the middle of a chain (review 29 N7). -/

open CatsEffectInLean.Proofs.Phase8.QueueSegs (jp1 jp3 jp4 jp5 jp7 jp8 cell0 cellRes cellWait rootUnc osJ)
open CatsEffectInLean.Proofs.Phase8.JoinRoot (rootF jn cn)

/-- The root at `joinNext` (the start of the join protocol), the child entry from the frame. -/
def j0R (o : Nat) : RFr CounterMask → LS :=
  fun w => ({ fib := rootF w.rt, heap := w.H, fibers := [w.g, w.c] },
    .flatMap (.pure .unit) (QH.joinNext o (listV [.fiber 1]) (listV [.nat 0])).fn)

theorem j0R_trR (o : Nat) : TrR (j0R o) := ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- `joinNext` with the child not done: one step to position 1. -/
theorem j0_jp1_F (o : Nat) :
    FR (fun w => w.c.outcome = none) (j0R o) (fun w => jp1 o w.rt w.H [w.g, w.c]) := by
  refine .step _ _ _ (j0R_trR o) (fun w hw => ?_) (.refl _)
  obtain ⟨rt, g, c, H⟩ := w
  simp only at hw
  have e : c = { c with outcome := none } := by cases c; simp_all
  rw [e]
  clear e hw
  unfold j0R jp1 rootF
  fsym_step

theorem jp3_jp4_F (o ci : Nat) :
    FR (fun _ => True) (fun w => jp3 o w.rt w.H [w.g, w.c] ci) (fun w => jp4 o w.rt w.H [w.g, w.c] ci) := by
  unfold jp3 jp4 rootUnc rootF osJ
  fsym_run 1

/-- `joinReg` with the child not done (position 4 to 5): the callback `(H.handles, join ci)` on
the child entry, one more handle. -/
theorem jp4_jp5_F (o ci : Nat) :
    FR (fun w => w.c.outcome = none) (fun w => jp4 o w.rt w.H [w.g, w.c] ci)
      (fun w => jp5 o (regR w ci).rt (regR w ci).H [(regR w ci).g, (regR w ci).c] ci w.H.handles) := by
  unfold jp4 jp5 regR rootUnc rootF osJ
  fsym_run 1

theorem jp5_jp7_F (o ci hd : Nat) :
    FR (fun _ => True) (fun w => jp5 o w.rt w.H [w.g, w.c] ci hd) (fun w => jp7 o w.rt w.H [w.g, w.c] ci hd) := by
  unfold jp5 jp7 rootUnc rootF osJ
  fsym_run 2

theorem jp7_jp8_F (o ci hd : Nat) :
    FR (fun w => w.H.conts[ci]? = some cell0) (fun w => jp7 o w.rt w.H [w.g, w.c] ci hd)
      (fun w => jp8 o w.rt w.H [w.g, w.c] ci hd) := by
  unfold jp7 jp8 rootUnc rootF osJ QueueSegs.rootWaitG cellWait
  unfold cell0
  fsym_run 4

/-! ## Root before the child exists (frame `AFr`) -/

abbrev FA := FChain {} counterMaskModel (envOfG qG) (TrA (M := CounterMask)) (fun _ : AFr CounterMask => True)

/-- The root start of each kind, in frame form: four steps from the first `run()` to
`joinNext`; the fourth step starts the child (`start`), so the end state has two fiber entries
and is not transparent (it is the start of the `RFr` part, `j0R`). -/
theorem root_init_boundedConc_F (cap : Nat)
    (hc : ¬ (QueueConcurrent.Kind.bounded == QueueConcurrent.Kind.bounded && cap == 0) = true) (s : List Op) :
    FA (fun w => QueueSegs.rootStart w.rt w.g (rootIO (.boundedConc cap) [s] [] (.join [0])))
      (fun w => QueueSegs.jStart (QueueConcurrent.objId .bounded cap 0) w.rt w.g (s.map Op.toVal) (stQ [] 0)) := by
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold QueueSegs.rootStart rootIO; fsym_run_q 4
  case e => funext w; cases s <;> rfl

theorem root_init_unboundedConc_F (s : List Op) :
    FA (fun w => QueueSegs.rootStart w.rt w.g (rootIO .unboundedConc [s] [] (.join [0])))
      (fun w => QueueSegs.jStart (QueueConcurrent.objId .bounded QueueFactory.intMax 0) w.rt w.g (s.map Op.toVal) (stQ [] 0)) := by
  have hc : ¬ (QueueConcurrent.Kind.bounded == QueueConcurrent.Kind.bounded && QueueFactory.intMax == 0) = true := by
    simp [QueueFactory.intMax]
  have h := root_init_boundedConc_F QueueFactory.intMax hc s
  simp only [rootIO, QueueFactory.newIO] at h ⊢
  exact h

theorem root_init_droppingConc_F (cap : Nat) (s : List Op) :
    FA (fun w => QueueSegs.rootStart w.rt w.g (rootIO (.droppingConc cap) [s] [] (.join [0])))
      (fun w => QueueSegs.jStart (QueueConcurrent.objId .dropping cap 0) w.rt w.g (s.map Op.toVal) (stQ [] 0)) := by
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold QueueSegs.rootStart rootIO; fsym_run_q 4
  case e => funext w; cases s <;> rfl

theorem root_init_circular_F (cap : Nat) (s : List Op) :
    FA (fun w => QueueSegs.rootStart w.rt w.g (rootIO (.circular cap) [s] [] (.join [0])))
      (fun w => QueueSegs.jStart (QueueConcurrent.objId .circular cap 0) w.rt w.g (s.map Op.toVal) (stQ [] 0)) := by
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold QueueSegs.rootStart rootIO; fsym_run_q 4
  case e => funext w; cases s <;> rfl

theorem root_init_synchronous_F (s : List Op) :
    FA (fun w => QueueSegs.rootStart w.rt w.g (rootIO .synchronous [s] [] (.join [0])))
      (fun w => QueueSegs.jStart (QueueConcurrent.syncObjId 0) w.rt w.g (s.map Op.toVal) sv0) := by
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold QueueSegs.rootStart rootIO; fsym_run_q 4
  case e => funext w; cases s <;> rfl

/-! ## Root after the child is done (frame `PFr`)

The child never runs again, so the root owns the whole heap and the fiber table; only its
resume tag and the ready list change (by its own preemptions). The chains start at the three
child-sensitive positions (`j0`, `jp4`, `jp7`) with the child done, and go on to the drain. -/

abbrev FP (P : PFr → Prop) := FChain {} counterMaskModel (envOfG qG) (TrP (M := CounterMask)) P

/-- The root at `joinNext` with the fiber table `fs` (child done). -/
def j0P (o : Nat) (fs : List (Fiber CounterMask)) : PFr → LS :=
  fun φ => ({ fib := rootF φ.rt, heap := φ.H, fibers := fs },
    .flatMap (.pure .unit) (QH.joinNext o (listV [.fiber 1]) (listV [.nat 0])).fn)

/-- The root at `joinNext` on the empty join list. -/
def jnP (o : Nat) (fs : List (Fiber CounterMask)) : PFr → LS := fun φ => jn o φ.rt φ.H fs

theorem j0_done_F (o : Nat) (g c : Fiber CounterMask) (oc : Outcome) :
    FP (fun _ => True) (j0P o [g, { c with outcome := some oc }])
      (fun φ => jnP o [g, { c with outcome := some oc }] ⟨φ.rt, QueueSegs.hJoined φ.H oc.toVal⟩) := by
  unfold j0P jnP jn rootF QueueSegs.hJoined
  fsym_run 4

theorem jp4_done_F (o ci : Nat) (g c : Fiber CounterMask) (oc : Outcome) :
    FP (fun _ => True) (fun φ => jp4 o φ.rt φ.H [g, { c with outcome := some oc }] ci)
      (fun φ => jnP o [g, { c with outcome := some oc }] ⟨φ.rt, QueueSegs.hJoined φ.H oc.toVal⟩) := by
  unfold jp4 jnP jn rootUnc rootF osJ QueueSegs.hJoined
  fsym_run 12

theorem jp7_res_F (o ci hd : Nat) (fs : List (Fiber CounterMask)) :
    FP (fun φ => φ.H.conts[ci]? = some cellRes) (fun φ => jp7 o φ.rt φ.H fs ci hd)
      (fun φ => jnP o fs ⟨φ.rt, QueueSegs.hJoined φ.H (Val.ocSucceeded .unit)⟩) := by
  unfold jp7 jnP jn rootUnc rootF osJ QueueSegs.hJoined
  unfold cellRes
  fsym_run 16

theorem jn_cn_F (o : Nat) (g c : Fiber CounterMask) (oc : Outcome) :
    FP (fun _ => True) (jnP o [g, { c with outcome := some oc }])
      (fun φ => cn o φ.rt φ.H [g, { c with outcome := some oc }]) := by
  unfold jnP jn cn rootF
  fsym_run 4

theorem cn_dr_F (o : Nat) (fs : List (Fiber CounterMask)) :
    FP (fun _ => True) (fun φ => cn o φ.rt φ.H fs) (fun φ => QueueSegs.dr o φ.rt φ.H fs) := by
  unfold cn QueueSegs.dr rootF
  fsym_run 2

/-- The root in the drain loop with the queue state value `sv` in cell 0. -/
def drV (o : Nat) (sv : Val) (fs : List (Fiber CounterMask)) : PFr → LS :=
  fun φ => QueueSegs.dr o φ.rt { φ.H with refs := [sv] } fs

theorem dr_some_aux_F (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : DecQ o k cap 0)
    (fs : List (Fiber CounterMask)) (a : Val) (q : List Val) (m : Nat) (sv : Val)
    (hs : QueueConcurrent.St.ofVal? sv = some { queue := a :: q, size := m + 1, takers := [], offerers := [] }) :
    FP (fun _ => True) (drV o sv fs)
      (fun φ => drV o (stQ q m) fs ⟨φ.rt, { φ.H with out := ev evDrained 0 a :: φ.H.out }⟩) := by
  obtain ⟨ho, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold drV QueueSegs.dr rootF; fsym_run_q 4
  case e => funext φ; unfold drV QueueSegs.dr drainIO QueueFactory.tryTakeIO; rw [hf]; rfl

theorem dr_some_F (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : DecQ o k cap 0)
    (fs : List (Fiber CounterMask)) (a : Val) (q : List Val) (m : Nat) :
    FP (fun _ => True) (drV o (stQ (a :: q) (m + 1)) fs)
      (fun φ => drV o (stQ q m) fs ⟨φ.rt, { φ.H with out := ev evDrained 0 a :: φ.H.out }⟩) :=
  dr_some_aux_F o k cap hq fs a q m _ (st_ofVal_stQ (a :: q) (m + 1))

/-- The root after `done(Succeeded(()))` with heap `H`. -/
def rootEnd (H : Heap) (fs : List (Fiber CounterMask)) : LS :=
  ({ fib := QueueSegs.rootDone, heap := H, fibers := fs }, .endFiber)

theorem dr_none_F (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : DecQ o k cap 0)
    (fs : List (Fiber CounterMask)) (n : Nat) :
    FP (fun _ => True) (drV o (stQ [] n) fs)
      (fun φ => rootEnd { φ.H with refs := [stQ [] n], trace := .outcomeCb .root (.succeeded .unit) :: φ.H.trace } fs) := by
  obtain ⟨ho, hf⟩ := hq
  unfold drV QueueSegs.dr rootF stQ rootEnd QueueSegs.rootDone
  fsym_run_q 14

/-! ## `run()` of a fiber entry at a new frame -/

/-- `run()` of the new child entry (`execR`) at any frame whose state cell holds `sv`. -/
theorem childNew_resume_F (o : Nat) (ss : List Val) (cbs : List (Nat × OutcomeCb)) (H : Heap)
    (fs : List (Fiber CounterMask)) (sv : Val) (hr : H.refs = [sv]) :
    resume {} counterMaskModel (envOfG qG) { fib := QueueSegs.childNew o ss cbs, heap := H, fibers := fs } =
      .continue ⟨(cBV o sv ss ⟨.execR, cbs, fs, H⟩).1, (cBV o sv ss ⟨.execR, cbs, fs, H⟩).2, 512, 1024, false⟩ := by
  have e : H = { H with refs := [sv] } := by cases H; simp_all
  rw [e]
  rfl

/-- `run()` of the root woken by the join callback: it records `joined` and continues at
`joinNext` on the empty join list. -/
theorem rootWokenG_resume (o : Nat) (rt : ResumeTag) (ci hd : Nat) (a : Val) (H : Heap)
    (fs : List (Fiber CounterMask)) :
    resume {} counterMaskModel (envOfG qG) { fib := rootWokenG o rt ci hd a, heap := H, fibers := fs } =
      .continue ⟨(jnP o fs ⟨.asyncContinueSuccessfulR, QueueSegs.hJoined H a⟩).1,
        (jnP o fs ⟨.asyncContinueSuccessfulR, QueueSegs.hJoined H a⟩).2, 512, 1024, false⟩ := by
  unfold rootWokenG QueueSegs.rootWaitG jnP jn rootF QueueSegs.hJoined
  msym_eq

end CatsEffectInLean.Proofs.Phase8.QueueFam2
