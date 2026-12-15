import CatsEffectInLean.Props.Phase8.DeferredOnce

/-!
# `deferredCompleteOnceWakesAll`: witness and wrong functions (batch 8.8, track N3)

Script `sc1 = [getter false, completer 1, getter true, completer 2]`. On the FIFO schedule the
root starts four fibers (ids 1–4), cancels fiber 3 before its first run, and joins all. Fiber 1
waits in `get`; fiber 2 completes with `1` (true) and wakes fiber 1; fiber 4 completes with `2`
(false); fiber 1 emits `Left(1)`. The run ends `Succeeded(())` and meets `Claim`
(`sat_claim`; all hypotheses hold: `deferredOnce_satisfiable`).

Wrong functions (decision 63 style; each is a wrong `get` or `complete` of the harness
semantics `dcall`, the environment meets `DEnv'` for it, and a FIFO run breaks `Claim`):

* `getNever`: `get` never returns (a lost wake-up): the run ends `blocked` (item 1);
* `completeTrue`: `complete` always returns true: two win events (item 2);
* `getZero`: `get` returns `0` without waiting: `Left(0)` has no win event (item 3).
-/

namespace CatsEffectInLean.Proofs.Phase8.DeferredOnce

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Props.Phase8.DeferredOnce

/-- An illegal call. -/
def bad : UserResult := { out := .throw { code := 999999, kind := .fatal } }

/-- Dispatch with harness semantics `dcall`; user code (even ids) throws error `0`. -/
def dispWith (dcall : DLam → Val → View → UserResult) (id : Nat) (a : Val) (v : View) : UserResult :=
  match DLam.ofId? id with
  | some l => dcall l a v
  | none => if isLibId id then bad else { out := .throw { code := 0 } }

def envWith (dcall : DLam → Val → View → UserResult) : UserEnv where
  call id a refs := dispWith dcall id a { refs }
  callV := dispWith dcall

/-- `DEnv` with harness semantics `dcall`. -/
def DEnv' (env : UserEnv) (dcall : DLam → Val → View → UserResult) : Prop :=
  ∀ (l : DLam) (arg : Val) (v : View), env.callV l.id arg v = dcall l arg v

theorem dlam_ofId (l : DLam) : DLam.ofId? l.id = some l := by
  have hc := WF.cloOfId_libFn l.toVal
  cases l <;> simp_all [DLam.ofId?, DLam.id, isLibId, DLam.toVal, ofCloVal_cloVal,
    DLam.ofFields] <;> omega

theorem w_denv (dcall : DLam → Val → View → UserResult) : DEnv' (envWith dcall) dcall := by
  intro l arg v
  show dispWith dcall l.id arg v = _
  simp [dispWith, dlam_ofId]

/-- The mirror environment. -/
def wEnv : UserEnv := envWith DLam.call

theorem wEnv_denv : DEnv wEnv := w_denv DLam.call

def sc1 : List Act := [.getter false, .completer 1, .getter true, .completer 2]

theorem sc1_has : HasCompleter sc1 := ⟨1, by decide⟩

def satObs : Obs :=
  { summary := .done (.succeeded .unit),
    out := [.left (.nat 1), .right (.pair (.nat 2) (.bool false)), .right (.pair (.nat 1) (.bool true))],
    refs := [], reports := [] }

theorem sat_run : runObs {} counterMaskModel wEnv 400 [] (root sc1) = some satObs := by
  decide +kernel

theorem sat_claim : Claim satObs := by
  refine ⟨rfl, by decide, ?_⟩
  intro a ha
  simp [satObs] at ha
  subst ha; simp [satObs]

/-- Satisfiability (decision 53): all hypotheses and the claim on one run. -/
theorem deferredOnce_satisfiable :
    DEnv wEnv ∧ HasCompleter sc1 ∧ outcomes {} counterMaskModel wEnv (root sc1) satObs ∧ Claim satObs :=
  ⟨wEnv_denv, sc1_has, ⟨400, [], by simp, sat_run⟩, sat_claim⟩

/-- A wrong `get` that never returns (a lost wake-up): it waits for the root fiber, which waits
for this getter in its join. -/
def getNever (l : DLam) (a : Val) (v : View) : UserResult :=
  match l with
  | .getK _ => { out := .prog (.flatMap (IO.joinOf 0 (v.outcome 0)) DLam.emitGot.fn) }
  | _ => DLam.call l a v

/-- A wrong `complete` that always returns true. -/
def completeTrue (l : DLam) (a : Val) (v : View) : UserResult :=
  match l with
  | .emitCmp n => DLam.call (.emitCmp n) (.bool true) v
  | _ => DLam.call l a v

/-- A wrong `get` that returns `0` without waiting. -/
def getZero (l : DLam) (a : Val) (v : View) : UserResult :=
  match l with
  | .getK _ => { out := .prog (.flatMap (.pure (.nat 0)) DLam.emitGot.fn) }
  | _ => DLam.call l a v

/-- The wrong-function check: the environment meets `DEnv'` for `dcall`, the script has a
completer, and a run's observation breaks `Claim`. -/
def Breaks (dcall : DLam → Val → View → UserResult) (o : Obs) : Prop :=
  DEnv' (envWith dcall) dcall ∧ HasCompleter sc1 ∧
    outcomes {} counterMaskModel (envWith dcall) (root sc1) o ∧ ¬ Claim o

def neverObs : Obs :=
  { summary := .blocked,
    out := [.right (.pair (.nat 2) (.bool false)), .right (.pair (.nat 1) (.bool true))],
    refs := [], reports := [] }

def trueObs : Obs :=
  { summary := .done (.succeeded .unit),
    out := [.left (.nat 1), .right (.pair (.nat 2) (.bool true)), .right (.pair (.nat 1) (.bool true))],
    refs := [], reports := [] }

def zeroObs : Obs :=
  { summary := .done (.succeeded .unit),
    out := [.right (.pair (.nat 2) (.bool false)), .right (.pair (.nat 1) (.bool true)), .left (.nat 0)],
    refs := [], reports := [] }

theorem never_run : runObs {} counterMaskModel (envWith getNever) 400 [] (root sc1) = some neverObs := by
  decide +kernel
theorem true_run : runObs {} counterMaskModel (envWith completeTrue) 400 [] (root sc1) = some trueObs := by
  decide +kernel
theorem zero_run : runObs {} counterMaskModel (envWith getZero) 400 [] (root sc1) = some zeroObs := by
  decide +kernel

theorem getNever_breaks : Breaks getNever neverObs :=
  ⟨w_denv _, sc1_has, ⟨400, [], by simp, never_run⟩, fun h => by have := h.1; simp [neverObs] at this⟩

theorem completeTrue_breaks : Breaks completeTrue trueObs :=
  ⟨w_denv _, sc1_has, ⟨400, [], by simp, true_run⟩, fun h => by
    have := h.2.1; revert this; decide⟩

theorem getZero_breaks : Breaks getZero zeroObs :=
  ⟨w_denv _, sc1_has, ⟨400, [], by simp, zero_run⟩, fun h => by
    have := h.2.2 (.nat 0) (by simp [zeroObs]); simp [zeroObs] at this⟩

end CatsEffectInLean.Proofs.Phase8.DeferredOnce
