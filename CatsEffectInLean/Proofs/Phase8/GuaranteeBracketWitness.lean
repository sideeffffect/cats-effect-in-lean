import CatsEffectInLean.Props.Phase8.GuaranteeBracket
import CatsEffectInLean.Proofs.Phase8.GuaranteeCaseBracketWitness

/-!
# `guaranteeIsUnitBracket`: satisfiability witness and wrong functions (batch 8.8, track N3)

User code (even ids) as in the track N witness (`GuaranteeCaseBracketWitness.wR`): id 2 is the
thunk `emit 3`; id 4 is `_ => IO.delay(emit 3)` (`rel = _ => f`); id 6 is
`_ => IO.raiseError(E2)` (`use = _ => io`); id 8 is `_ => IO.unit` (the wrong `rel`).
`ioOf (nat 0) = IO.raiseError(E2)` (`io`), `ioOf (nat 2) = IO.delay(emit 3)` (`f`),
`ioOf (nat 1) = IO.unit`.

* `guaranteeIsUnitBracket_satisfiable`: all hypotheses hold; both sides have the exact outcome
  set `{Errored(E2), out = [3]}` (`outcomesPList`, kernel): the finalizer runs once, the error
  stays.
* `wrongRel_differs`: `rel = _ => IO.unit` (a `bracket` that drops `f`): the right side's exact
  set is `{Errored(E2), out = []}`.
* `wrongGuarantee_differs`: the left side with the finalizer `IO.unit` (a `guarantee` that never
  runs `f`) has the exact set `{Errored(E2), out = []}`, not the right side's set.
-/

namespace CatsEffectInLean.Proofs.Phase8.GuaranteeBracket

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Model.Bracket
open CatsEffectInLean.Props.Phase8.GuaranteeBracket
open CatsEffectInLean.Props.Phase8.GuaranteeCaseBracket (UserFnOK)
open CatsEffectInLean.Proofs.Phase8.GuaranteeCaseBracket (wR wUser wR_ok wObs wObsNoFin)

def gIoOf : Val → IO
  | .nat 0 => .error { code := 2 }
  | .nat 2 => .delay (.user 2)
  | _ => .pure .unit

def gDisp (id : Nat) (a : Val) (v : View) : UserResult :=
  match BLam.ofId? id with
  | some l => call wUser gIoOf l a v
  | none => wUser id a v

def gEnv : UserEnv where
  call id a refs := gDisp id a { refs }
  callV := gDisp

theorem gEnv_even (id : Nat) (hid : id % 2 = 0) (a : Val) (v : View) :
    gEnv.callV id a v = wR (id / 2) := by
  show gDisp id a v = _
  simp [gDisp, BLam.ofId?_even hid, wUser]

theorem gWf (p : IO) (hp : WF.progOK lib (fun h => ([] : List Handle).contains h) p = true) :
    WellFormed lib [] gEnv p := by
  refine ⟨hp, fun id hid arg v => ⟨fun w _ => ?_, ?_⟩, ?_⟩
  · rw [gEnv_even id hid, gEnv_even id hid]
  · rw [gEnv_even id hid]; exact wR_ok _ _ _
  · refine WF.pollOpaque_of_const gEnv (fun id => wR (id / 2)) [2, 4, 6, 8]
      { out := .throw { code := 0 } } (fun id arg v hid => gEnv_even id hid arg v)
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

theorem guaranteeIsUnitBracket_satisfiable :
    ∃ (env : UserEnv) (ioOf : Val → IO) (s fs u : Val) (use rel : Nat),
      LibEnv env ioOf ∧ ioOf u = .pure .unit ∧ IOI.Lam.constProg env use (ioOf s) ∧
      IOI.Lam.constProg env rel (ioOf fs) ∧
      WellFormed lib [] env (ioOf s) ∧ WellFormed lib [] env (ioOf fs) ∧
      WellFormed lib [] env (guaranteeIO (.ext s) (.ext fs)) ∧
      UserFnOK use ∧ UserFnOK rel ∧
      outcomesPList {} counterMaskModel env 400 (guaranteeIO (.ext s) (.ext fs)) = some [wObs] ∧
      outcomesPList {} counterMaskModel env 400 (bracketIO (.ext u) use rel) = some [wObs] := by
  refine ⟨gEnv, gIoOf, .nat 0, .nat 2, .nat 1, 6, 4,
    libEnv_of_dispatch gEnv gIoOf wUser (fun _ _ _ => rfl), rfl,
    fun a v => gEnv_even 6 rfl a v, fun a v => gEnv_even 4 rfl a v,
    gWf _ (by decide +kernel), gWf _ (by decide +kernel), gWf _ (by decide +kernel),
    ⟨rfl, by decide +kernel⟩, ⟨rfl, by decide +kernel⟩, by decide +kernel, by decide +kernel⟩

/-- The wrong `rel = _ => IO.unit` (id 8) drops the finalizer: the exact sets differ. -/
theorem wrongRel_differs :
    outcomesPList {} counterMaskModel gEnv 400 (bracketIO (.ext (.nat 1)) 6 8) = some [wObsNoFin] := by
  decide +kernel

/-- A wrong `guarantee` that never runs the finalizer (the left side with `IO.unit` as `f`): the
exact sets differ from the right side's `[wObs]`. -/
theorem wrongGuarantee_differs :
    outcomesPList {} counterMaskModel gEnv 400 (guaranteeIO (.ext (.nat 0)) (.ext (.nat 1))) = some [wObsNoFin] := by
  decide +kernel

end CatsEffectInLean.Proofs.Phase8.GuaranteeBracket
