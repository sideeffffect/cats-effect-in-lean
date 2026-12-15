import CatsEffectInLean.Props.Phase8.GuaranteeCaseBracket
import CatsEffectInLean.Model.EnumP

/-!
# `guaranteeCaseIsUnitBracketCase`: satisfiability witness and wrong function (track N)

Decision 53: one concrete input meets all hypotheses together and reaches the interesting case.
User code (even ids): id 2 is the thunk `emit 3`; id 4 is `_ => IO.delay(emit 3)` (the
finalizer `f`, and also `rel`, which then is `(_, e) => f(e)`); id 6 is `_ => IO.raiseError(E2)`
(`use = _ => io`); id 8 is `_ => IO.unit` (the wrong `rel`). `ioOf (nat 0) = IO.raiseError(E2)`
(`io`), `ioOf (nat 1) = IO.unit`.

* `guaranteeCaseIsUnitBracketCase_satisfiable`: all hypotheses hold (the first form had
  `WellFormed` of the right side, which is never true: see the statement's doc); both sides have the exact
  outcome set `{Errored(E2), out = [3]}` (`outcomesPList`, kernel): the finalizer runs once and
  the error stays.
* `wrongRel_differs`: with `rel = _ => IO.unit` (it drops `f`; `RelIsSnd` fails) the right side's
  exact set is `{Errored(E2), out = []}`, so the conclusion is false: the statement detects a
  `bracketCase` that does not pass the outcome to `f`.
-/

namespace CatsEffectInLean.Proofs.Phase8.GuaranteeCaseBracket

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Model.Bracket
open CatsEffectInLean.Props.Phase8.GuaranteeCaseBracket

def wR : Nat → UserResult
  | 1 => { effects := [.emit (.nat 3)], out := .ret .unit }
  | 2 => { out := .prog (.delay (.user 2)) }
  | 3 => { out := .prog (.error { code := 2 }) }
  | 4 => { out := .prog (.pure .unit) }
  | _ => { out := .throw { code := 0 } }

def wUser (id : Nat) (_ : Val) (_ : View) : UserResult := wR (id / 2)

def wIoOf : Val → IO
  | .nat 0 => .error { code := 2 }
  | _ => .pure .unit

def wDisp (id : Nat) (a : Val) (v : View) : UserResult :=
  match BLam.ofId? id with
  | some l => call wUser wIoOf l a v
  | none => wUser id a v

def wEnv : UserEnv where
  call id a refs := wDisp id a { refs }
  callV := wDisp

theorem wEnv_even (id : Nat) (hid : id % 2 = 0) (a : Val) (v : View) :
    wEnv.callV id a v = wR (id / 2) := by
  show wDisp id a v = _
  simp [wDisp, BLam.ofId?_even hid, wUser]

theorem captured2 (mem : Handle → Bool) : WF.capOK lib mem 2 = true :=
  WF.capOK_of_none _ _ _ (by decide)

theorem wR_ok (n : Nat) (R : Handle → Prop) (v : View) : WF.ResultOK lib R v (wR n) := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => simp [wR, WF.ResultOK, WF.EffectsOK, WF.OutOK, WF.progOK, WF.fnOK,
      Val.handles, captured2]
  | _ + 5 => simp [wR, WF.ResultOK, WF.EffectsOK, WF.OutOK]

theorem wWf (p : IO) (hp : WF.progOK lib (fun h => ([] : List Handle).contains h) p = true) :
    WellFormed lib [] wEnv p := by
  refine ⟨hp, fun id hid arg v => ⟨fun w _ => ?_, ?_⟩, ?_⟩
  · rw [wEnv_even id hid, wEnv_even id hid]
  · rw [wEnv_even id hid]; exact wR_ok _ _ _
  · refine WF.pollOpaque_of_const wEnv (fun id => wR (id / 2)) [2, 4, 6, 8]
      { out := .throw { code := 0 } } (fun id arg v hid => wEnv_even id hid arg v)
      (by decide +kernel) ?_ ?_ (fun _ _ => rfl)
    · intro id hid hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      obtain h | h : id / 2 = 0 ∨ 5 ≤ id / 2 := by omega
      · simp only [h]; rfl
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
        simp only [hk, show 5 + k = k + 5 by omega]; rfl
    · intro σ _ k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;>
        simp [wR, WF.rnResult, WF.rnEffect, WF.rnVal, WF.rnIO, WF.rnFn_user_of_all σ 2 (by decide +kernel)]

def wObs : Obs := { summary := .done (.errored { code := 2 }), out := [.nat 3], refs := [], reports := [] }

def wObsNoFin : Obs := { summary := .done (.errored { code := 2 }), out := [], refs := [], reports := [] }

theorem guaranteeCaseIsUnitBracketCase_satisfiable :
    ∃ (env : UserEnv) (ioOf : Val → IO) (s u : Val) (k use rel : Nat),
      LibEnv env ioOf ∧ ioOf u = .pure .unit ∧ IOI.Lam.constProg env use (ioOf s) ∧
      RelIsSnd env rel k ∧
      WellFormed lib [] env (ioOf s) ∧
      WellFormed lib [] env (guaranteeCaseIO (.ext s) k) ∧
      UserFnOK use ∧ UserFnOK rel ∧
      outcomesPList {} counterMaskModel env 400 (guaranteeCaseIO (.ext s) k) = some [wObs] ∧
      outcomesPList {} counterMaskModel env 400 (bracketCaseIO (.ext u) use rel) = some [wObs] := by
  refine ⟨wEnv, wIoOf, .nat 0, .nat 1, 4, 6, 4, libEnv_of_dispatch wEnv wIoOf wUser (fun _ _ _ => rfl),
    rfl, fun a v => wEnv_even 6 rfl a v,
    fun a oc v => by rw [wEnv_even 4 rfl, wEnv_even 4 rfl],
    wWf _ (by decide +kernel), wWf _ (by decide +kernel), ⟨rfl, by decide +kernel⟩,
    ⟨rfl, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- The wrong `rel = _ => IO.unit` (id 8) drops the finalizer: the exact sets differ. -/
theorem wrongRel_differs :
    outcomesPList {} counterMaskModel wEnv 400 (bracketCaseIO (.ext (.nat 1)) 6 8) = some [wObsNoFin] := by
  decide +kernel

end CatsEffectInLean.Proofs.Phase8.GuaranteeCaseBracket
