import Lean
import CatsEffectInLean.Proofs.Phase8.OneChildHarness
import CatsEffectInLean.Props.Phase7.Dequeue

/-!
# The Dequeue harness as a one-child harness (track Q11, batch 8.16)

The Dequeue harness (`Props/Phase7/Dequeue.lean`, closures `DH`, namespace 124) has the shape of
the Queue harness: start one child, join it, cancel it, drain. This module gives:

* `dG`, `dhenvAt`, `dhenv_callV_lib`: the environment `henv natLe` as `envOfG dG`, and its
  dispatcher at a library closure with the id decoded (the mirrored dispatchers of `Dequeue`,
  `PQueue`, `QueueFactory` and `DH`; no decoder copy: the equation is proved from the real
  `ofId?` functions);
* `dequeueProfile` and the tactics `dfsym_step`, `dfsym_run`, `dmsym_eq`: the symbolic run of
  tracks Q4/Q5 with this environment;
* `dN : HN`: the five terms of the Dequeue harness;
* `dHI : Harness`: the root join protocol, the root after the join, the child's end and the
  woken root, each a symbolic run of the real model with `henv natLe`.
-/

namespace CatsEffectInLean.Proofs.Phase8.DequeueHI

open Lean Elab Tactic Meta
open CatsEffectInLean.Model CatsEffectInLean.Model.Codec
open CatsEffectInLean.Std
open CatsEffectInLean.Props.Phase7.Dequeue
open CatsEffectInLean.Proofs.Phase8.SeqEnv CatsEffectInLean.Proofs.Phase8.SymRun
open CatsEffectInLean.Proofs.Phase8.MSymRun CatsEffectInLean.Proofs.Phase8.FamSymRun
open CatsEffectInLean.Proofs.Phase8.FamChain
open CatsEffectInLean.Proofs.Phase8.MultiFiber (MStep)
open CatsEffectInLean.Proofs.Phase8.SyncHandoffTactic (qcAt qcObjAt qaAt qaObjAt qfAt)
open CatsEffectInLean.Proofs.Phase8.OneChildHarness

set_option autoImplicit false
set_option maxRecDepth 20000

/-! ## The environment and its decoded dispatcher -/

/-- The environment of the Dequeue statements. -/
abbrev denv : UserEnv := henv PQueue.natLe

def dlAt (c : Val) : Option Dequeue.DL :=
  match (some c).bind ofCloVal with
  | some (k, tag, fs) => if k == Dequeue.ns then Dequeue.DL.ofFields tag fs else none
  | none => none

def dlObjAt (c : Val) : Option (Nat × Nat × Nat) :=
  match (some c).bind ofCloVal with
  | some (120, 100, [.nat cap, .ref s, .nat v]) => some (cap, s, v)
  | _ => none

def plAt (c : Val) : Option PQueue.PL :=
  match (some c).bind ofCloVal with
  | some (k, tag, fs) => if k == PQueue.ns then PQueue.PL.ofFields tag fs else none
  | none => none

def plObjAt (c : Val) : Option (Nat × Nat × Nat) :=
  match (some c).bind ofCloVal with
  | some (122, 100, [.nat cap, .ref s, .nat v]) => some (cap, s, v)
  | _ => none

def dhAt (c : Val) : Option DH :=
  match (some c).bind ofCloVal with
  | some (k, tag, fs) => if k == hns then DH.ofFields tag fs else none
  | none => none

/-- `denv.callV` at the library closure `c`, with the id decoded. -/
def dhenvAt (c : Val) (a : Val) (v : View) : UserResult :=
  (match dlAt c with
   | some l => some (Dequeue.call l a v)
   | none =>
     match dlObjAt c with
     | some _ => some { out := .throw Dequeue.objCallErr }
     | none => none).getD
  ((match plAt c with
    | some l => some (PQueue.call PQueue.natLe l a v)
    | none =>
      match plObjAt c with
      | some _ => some { out := .throw PQueue.objCallErr }
      | none => none).getD
  ((match (match qcAt c with
      | some l => some (QueueConcurrent.call l a v)
      | none =>
        match qcObjAt c with
        | some _ => some { out := .throw QueueConcurrent.objCallErr }
        | none => none) with
    | some r => some r
    | none =>
      match (match qaAt c with
          | some l => some (QueueAsync.call l a v)
          | none =>
            match qaObjAt c with
            | some _ => some { out := .throw QueueAsync.objCallErr }
            | none => none) with
      | some r => some r
      | none => (qfAt c).map fun l => QueueFactory.QF.call l a).getD
  (match dhAt c with
   | some l => l.call a v
   | none => illTyped)))

theorem dhenv_callV_lib (c : Val) : denv.callV (2 * valToNat c + 1) = dhenvAt c := by
  funext a v
  simp only [denv, henv, Dequeue.env, Dequeue.call?, Dequeue.DL.ofId?, Dequeue.objOf?, PQueue.env,
    PQueue.call?, PQueue.PL.ofId?, PQueue.objOf?, QueueFactory.env, QueueFactory.call?,
    QueueConcurrent.call?, QueueAsync.call?, QueueConcurrent.QC.ofId?, QueueConcurrent.Obj.ofId?,
    QueueAsync.QA.ofId?, QueueAsync.Obj.ofId?, QueueFactory.QF.ofId?, harnessU, DH.ofId?, SyncHandoffTactic.isLibId_lib,
    CatsEffectInLean.Model.WF.cloOfId_libFn, ite_true]
  rfl

/-- The dispatcher family of the Dequeue harness: every fuel level is `denv.callV`. -/
def dG : GoT := fun _ => denv.callV

theorem denv_eq : denv = envOfG dG := rfl

def dStepP (_u : UserEnv) (_decM : Nat → Option Mutex.ML) (_decB : Nat → Option Bracket.BLam)
    (_uc : Nat → Val → View → UserResult) (id : Nat) : Val → View → UserResult :=
  denv.callV id

def dAtP (_decM : Nat → Option Mutex.ML) (_decB : Nat → Option Bracket.BLam)
    (_uc : Nat → Val → View → UserResult) (V : Val) : Val → View → UserResult :=
  dhenvAt V

theorem dG_succ (k : Nat) (id : Nat) :
    dG (k + 1) id = dStepP denv Mutex.ML.ofId? Bracket.BLam.ofId? (dG k) id := rfl

theorem dG_lib (k : Nat) (V : Val) :
    dG (k + 1) (2 * valToNat V + 1) = dAtP Mutex.ML.ofId? Bracket.BLam.ofId? (dG k) V :=
  dhenv_callV_lib V

/-- The profile of the Dequeue harness. -/
def dequeueProfile : Profile where
  goE := mkConst ``dG
  u := mkConst ``denv
  goStepP := ``dStepP
  goAtP := ``dAtP
  succ := ``dG_succ
  lib := ``dG_lib
  simpExtra := [``CatsEffectInLean.Model.Codec.unlistV_listV,
    ``CatsEffectInLean.Proofs.Phase8.QueueChild.unlistV_pair_listV]

/-- `dfsym_step`: `QueueFam2.fsym_step` with the Dequeue profile. -/
def dfsymStepTac : TacticM Unit := do
  let goal ← getMainGoal
  let ty ← whnfR (← instantiateMVars (← goal.getType))
  unless ty.isAppOfArity ``MStep 6 do throwError "dfsym_step: goal is not MStep: {ty}"
  let args := ty.getAppArgs
  let cfg := args[1]!
  let mm := args[2]!
  let env := args[3]!
  let s := args[4]!
  let t := args[5]!
  let prof := dequeueProfile
  let pf ← goal.withContext do
    let hyps ← ctxHyps
    withSymCtx prof env hyps fun c sv => do
      let sub (e : Expr) : Expr := e.replace fun x => if x == prof.goE then some sv.G else none
      let (s', pf) ← symStep c cfg mm sv.envG (sub s) 0
      unless ← isDefEq s' (sub t) do
        throwError "dfsym_step: the next state is not the target:\n{(← ppExpr s').pretty.take 6000}"
      mkLambdaFVars sv.all pf
  let pf' ← applySymCtx prof pf
  goal.assign (← mkExpectedTypeHint pf' ty)
  replaceMainGoal []

elab "dfsym_step" : tactic => dfsymStepTac

/-- `dfsym_run n`: `fsym_run n` with the Dequeue profile. -/
elab "dfsym_run" n:num : tactic => fsymRunWith dequeueProfile n.getNat

/-- `dmsym_eq`: `msym_eq` with the Dequeue profile. -/
elab "dmsym_eq" : tactic => msymEqWith dequeueProfile

/-! ## The terms -/

/-- The five terms of the Dequeue harness. -/
def dN : HN where
  jNext o fs js := (DH.joinNext o fs js).fn
  jRec o fs j js := (DH.joinRec o fs j js).fn
  cNext o t := (DH.cancelNext o t).fn
  drIO o := drainIO o
  sIO o s := scriptIO o 0 s

abbrev MS (s t : CatsEffectInLean.Proofs.Phase8.QueueFam.LS) : Prop := MStep {} cmm (envOfG dG) s t

open CatsEffectInLean.Proofs.Phase8.JoinRoot (rootF)

theorem d_j0_jp1 (o : Nat) (rt : ResumeTag) (g c : Fiber CM) (H : Heap) (hc : c.outcome = none) :
    MS (dN.j0R o ⟨rt, g, c, H⟩) (dN.jp1 o rt H [g, c]) := by
  have e : c = { c with outcome := none } := by cases c; simp_all
  rw [e]
  clear e hc
  unfold HN.j0R HN.jp1 dN rootF
  dfsym_step


open CatsEffectInLean.Proofs.Phase8.QueueSegs (cell0 cellInit cellRes cellWait trJoin childDone hJoined)
open CatsEffectInLean.Proofs.Phase8.QueueChild (childF)
open CatsEffectInLean.Proofs.Phase8.QueueFamL (doneL)
open CatsEffectInLean.Proofs.Phase8.QueueFam3 (TrD)

theorem d_jp1_jp2 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) :
    MS (dN.jp1 o rt H fs) (dN.jp2 o rt H fs) := by
  unfold HN.jp1 HN.jp2 HN.osJ dN rootF
  dfsym_step

theorem d_jp2_jp3 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) :
    MS (dN.jp2 o rt H fs) (dN.jp3 o rt { H with conts := H.conts ++ [cell0] } fs H.conts.length) := by
  unfold HN.jp2 HN.jp3 HN.osJ dN rootF cell0
  dfsym_step

theorem d_jp3_jp4 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) (ci : Nat) :
    MS (dN.jp3 o rt H fs ci) (dN.jp4 o rt H fs ci) := by
  unfold HN.jp3 HN.jp4 HN.rootUnc HN.osJ dN rootF
  dfsym_step

theorem d_jp4_jp5 (o : Nat) (rt : ResumeTag) (H : Heap) (g c : Fiber CM) (ci : Nat) (hc : c.outcome = none) :
    MS (dN.jp4 o rt H [g, c] ci)
      (dN.jp5 o rt { H with handles := H.handles + 1 } [g, { c with callbacks := (H.handles, .join ci) :: c.callbacks }]
        ci H.handles) := by
  have e : c = { c with outcome := none } := by cases c; simp_all
  rw [e]
  clear e hc
  unfold HN.jp4 HN.jp5 HN.rootUnc HN.osJ dN rootF
  dfsym_step

theorem d_jp5_jp6 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) (ci hd : Nat) :
    MS (dN.jp5 o rt H fs ci hd) (dN.jp6 o rt H fs ci hd) := by
  unfold HN.jp5 HN.jp6 HN.rootUnc HN.osJ dN rootF
  dfsym_step

theorem d_jp6_jp7 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) (ci hd : Nat) :
    MS (dN.jp6 o rt H fs ci hd) (dN.jp7 o rt H fs ci hd) := by
  unfold HN.jp6 HN.jp7 HN.rootUnc HN.osJ dN rootF
  dfsym_step

theorem d_jp7_jp8 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) (ci hd : Nat)
    (hc : H.conts[ci]? = some cell0) :
    MS (dN.jp7 o rt H fs ci hd) (dN.jp8 o rt H fs ci hd) := by
  unfold HN.jp7 HN.jp8 HN.rootUnc HN.osJ HN.rootWaitG dN rootF cellWait
  unfold cell0 at hc
  dfsym_step

/-! ## The root after the child is done -/

abbrev FD (c : Fiber CM) (P : QueueFam3.DFr CM → Prop) (S T : QueueFam3.DFr CM → CatsEffectInLean.Proofs.Phase8.QueueFam.LS) : Prop :=
  FChain {} cmm (envOfG dG) (TrD c) P S T

theorem d_j0_done (o : Nat) (c : Fiber CM) (oc : Outcome) :
    FD { c with outcome := some oc } (fun _ => True) (dN.j0D o { c with outcome := some oc })
      (fun φ => dN.jnD o { c with outcome := some oc } ⟨φ.rt, φ.g, hJoined φ.H oc.toVal⟩) := by
  unfold HN.j0D HN.jnD HN.jn dN rootF hJoined
  dsimp only [FD, CM, cmm]
  dfsym_run 4

theorem d_jp4_done (o ci : Nat) (c : Fiber CM) (oc : Outcome) :
    FD { c with outcome := some oc } (fun _ => True) (fun φ => dN.jp4 o φ.rt φ.H [φ.g, { c with outcome := some oc }] ci)
      (fun φ => dN.jnD o { c with outcome := some oc } ⟨φ.rt, φ.g, hJoined φ.H oc.toVal⟩) := by
  unfold HN.jp4 HN.jnD HN.jn HN.rootUnc HN.osJ dN rootF hJoined
  dsimp only [FD, CM, cmm]
  dfsym_run 12

theorem d_jp7_res (o ci hd : Nat) (c : Fiber CM) :
    FD c (fun φ => φ.H.conts[ci]? = some cellRes) (fun φ => dN.jp7 o φ.rt φ.H [φ.g, c] ci hd)
      (fun φ => dN.jnD o c ⟨φ.rt, φ.g, hJoined φ.H (Val.ocSucceeded .unit)⟩) := by
  unfold HN.jp7 HN.jnD HN.jn HN.rootUnc HN.osJ dN rootF hJoined
  unfold cellRes
  dsimp only [FD, CM, cmm]
  dfsym_run 16

theorem d_jn_cn (o : Nat) (c : Fiber CM) (oc : Outcome) :
    FD { c with outcome := some oc } (fun _ => True) (dN.jnD o { c with outcome := some oc })
      (dN.cnD o { c with outcome := some oc }) := by
  unfold HN.jnD HN.cnD HN.jn HN.cn dN rootF
  dsimp only [FD, CM, cmm]
  dfsym_run 4

theorem d_cn_dr (o : Nat) (c : Fiber CM) :
    FD c (fun _ => True) (dN.cnD o c) (fun φ => dN.dr o φ.rt φ.H [φ.g, c]) := by
  unfold HN.cnD HN.cn HN.dr dN rootF
  dsimp only [FD, CM, cmm]
  dfsym_run 2

/-! ## The child's end and the woken root -/

theorem d_end_none (o : Nat) (rs : List Val) (rt : ResumeTag) (fs : List (Fiber CM)) (H : Heap) :
    MS (dN.cBL o rs [] ⟨rt, [], fs, H⟩) (doneL rs H fs) := by
  unfold HN.cBL dN childF doneL childDone
  dfsym_step

theorem d_end_init (o : Nat) (rs : List Val) (hd j : Nat) (rt : ResumeTag) (fs : List (Fiber CM)) (H : Heap)
    (hj : H.conts[j]? = some cellInit) :
    MS (dN.cBL o rs [] ⟨rt, [(hd + 1, .join j)], fs, H⟩)
      (doneL rs { H with trace := trJoin H j, conts := H.conts.set j cellRes } fs) := by
  unfold HN.cBL dN childF doneL childDone trJoin cellRes
  unfold cellInit at hj
  dfsym_step

theorem d_end_wait (o o' : Nat) (rs : List Val) (hd j hd' : Nat) (rt rt' : ResumeTag) (c : Fiber CM)
    (H : Heap) (hj : H.conts[j]? = some cellWait) :
    MS (dN.cBL o rs [] ⟨rt, [(hd + 1, .join j)], [dN.rootWaitG o' rt' j hd', c], H⟩)
      (doneL rs { H with trace := trJoin H j, conts := H.conts.set j cellRes, ready := H.ready ++ [.fiber 0] }
        [dN.rootWokenG o' rt' j hd' (Val.ocSucceeded .unit), c]) := by
  unfold HN.cBL dN childF doneL childDone trJoin cellRes HN.rootWokenG HN.rootWaitG HN.osJ
  unfold cellWait at hj
  dfsym_step

theorem d_woken_resume (o : Nat) (rt : ResumeTag) (ci hd : Nat) (a : Val) (H : Heap) (fs : List (Fiber CM)) :
    resume {} cmm (envOfG dG) { fib := dN.rootWokenG o rt ci hd a, heap := H, fibers := fs } =
      .continue ⟨(dN.jn o .asyncContinueSuccessfulR (hJoined H a) fs).1,
        (dN.jn o .asyncContinueSuccessfulR (hJoined H a) fs).2, 512, 1024, false⟩ := by
  unfold HN.rootWokenG HN.rootWaitG HN.osJ HN.jn dN rootF hJoined
  dsimp only [CM, cmm]
  dmsym_eq

/-! ## The instance -/

/-- The Dequeue harness as a one-child harness (environment `henv natLe`). -/
def dHI : Harness where
  N := dN
  env := envOfG dG
  j0_jp1 := d_j0_jp1
  jp1_jp2 := d_jp1_jp2
  jp2_jp3 := d_jp2_jp3
  jp3_jp4 := d_jp3_jp4
  jp4_jp5 := d_jp4_jp5
  jp5_jp6 := d_jp5_jp6
  jp6_jp7 := d_jp6_jp7
  jp7_jp8 := d_jp7_jp8
  j0_done_D := d_j0_done
  jp4_done_D := d_jp4_done
  jp7_res_D := d_jp7_res
  jn_cn_D := d_jn_cn
  cn_dr_D := d_cn_dr
  end_none := d_end_none
  end_init := d_end_init
  end_wait := d_end_wait
  woken_resume := d_woken_resume

/-- The environment of `dHI` is the environment of the Dequeue statements. -/
theorem dHI_env : dHI.env = henv PQueue.natLe := rfl


/-! ## The root start (frame `AFr`), for the four targets of `std.Dequeue.queueTwin` -/

open CatsEffectInLean.Proofs.Phase8.QueueFam3 (TrA0)
open CatsEffectInLean.Proofs.Phase8.QueueSegs (rootStart)
open CatsEffectInLean.Proofs.Phase8.QueueChild (stQ)

abbrev FA0 := FChain {} counterMaskModel (envOfG dG) (TrA0 (M := CounterMask)) (fun _ : AFr CounterMask => True)

/-- `Dequeue.bounded(cap)` (variant 0): from the start to `joinNext`, cell 0 holds
`State.empty`. -/
theorem d_root_init_dq (cap : Nat) (s : List Op) :
    FA0 (fun w => rootStart w.rt w.g (rootIO (.dq cap) 0 [s] [] (.join [0])))
      (fun w => dN.jStartL (Dequeue.objId cap 0 0) w.rt w.g (s.map Op.toVal) [Dequeue.St.empty.toVal]) := by
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold rootStart rootIO; dfsym_run 4
  case e => funext w; cases s <;> rfl

/-- `Dequeue.unbounded` (variant 0) = `bounded(Int.MaxValue)`. -/
theorem d_root_init_dqU (s : List Op) :
    FA0 (fun w => rootStart w.rt w.g (rootIO .dqU 0 [s] [] (.join [0])))
      (fun w => dN.jStartL (Dequeue.objId Dequeue.intMax 0 0) w.rt w.g (s.map Op.toVal) [Dequeue.St.empty.toVal]) := by
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold rootStart rootIO; dfsym_run 4
  case e => funext w; cases s <;> rfl

/-- The twin `Queue.bounded(cap)` (a `boundedForConcurrent` object) in the Dequeue harness. -/
theorem d_root_init_qBounded (cap : Nat)
    (hc : ¬ (QueueConcurrent.Kind.bounded == QueueConcurrent.Kind.bounded && cap == 0) = true) (s : List Op) :
    FA0 (fun w => rootStart w.rt w.g (rootIO (.q (.boundedConc cap)) 0 [s] [] (.join [0])))
      (fun w => dN.jStartL (QueueConcurrent.objId .bounded cap 0) w.rt w.g (s.map Op.toVal) [stQ [] 0]) := by
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold rootStart rootIO; dfsym_run 4
  case e => funext w; cases s <;> rfl

/-- The twin `Queue.unbounded` (`bounded(Int.MaxValue)` for `Concurrent`) in the Dequeue harness. -/
theorem d_root_init_qUnbounded (s : List Op) :
    FA0 (fun w => rootStart w.rt w.g (rootIO (.q .unboundedConc) 0 [s] [] (.join [0])))
      (fun w => dN.jStartL (QueueConcurrent.objId .bounded QueueFactory.intMax 0) w.rt w.g (s.map Op.toVal)
        [stQ [] 0]) := by
  have hc : ¬ (QueueConcurrent.Kind.bounded == QueueConcurrent.Kind.bounded && QueueFactory.intMax == 0) = true := by
    simp [QueueFactory.intMax]
  have h := d_root_init_qBounded QueueFactory.intMax hc s
  simp only [rootIO, newIO, QueueFactory.newIO] at h ⊢
  exact h
end CatsEffectInLean.Proofs.Phase8.DequeueHI
