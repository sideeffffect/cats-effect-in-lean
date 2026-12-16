import CatsEffectInLean.Props.Phase8.FinalizerThrowRaise
import CatsEffectInLean.Model.EnumP

/-!
# `finalizerErrorKeepsPrimary`: refutation (CE-0160), witness, wrong function, fixed twin

Track N10 (Phase 8 batch 8.15; review batch 34 N5). `IO.scala` =
`core/shared/src/main/scala/cats/effect/IO.scala` at `v3.7.1`.

User code (even ids `2 * n`, the argument decides only "is it `Outcome.errored`"):

* id 2: the throw form, `{ case Errored(_) => throw E2; case _ => IO.unit }`;
* id 4: the raise form, `{ case Errored(_) => IO.raiseError(E2); case _ => IO.unit }`;
* id 6: `use` of the `bracketCase` part, `_ => IO.raiseError(E1)`.

Ids 2 and 4 also serve as `release(a, oc)` (the argument `(a, Errored(_))` counts as `Errored`).
`ioOf (nat 0) = IO.raiseError(E1)` (the `guaranteeCase` source), `ioOf (nat 1) = IO.pure(7)` (the
`bracketCase` source). `E1` = code 21, `E2` = code 22.

Exact outcome sets (`outcomesPList`, `EqvP` schedules, kernel):

| Program | Outcome | Reported |
|---|---|---|
| `IO#guaranteeCase`, throw form (`throw_outcomes`) | `Errored(E2)` | none |
| `IO#guaranteeCase`, raise form (`raise_outcomes`, witness) | `Errored(E1)` | `E2` |
| kernel default `guaranteeCase`, raise form (`kernel_raise_outcomes`, wrong function) | `Errored(E1)` | none |
| fixed twin, throw form (`fixed_throw_outcomes`) | `Errored(E1)` | `E2` |
| fixed twin, raise form (`fixed_raise_outcomes`) | `Errored(E1)` | `E2` |
| `IO#bracketCase`, release throws (`bc_throw_outcomes`) | `Errored(E2)` | none |
| `IO#bracketCase`, release raises (`bc_raise_outcomes`, witness) | `Errored(E1)` | `E2` |
| fixed twin, `bracketCase`, both forms (`fixed_bc_*_outcomes`) | `Errored(E1)` | `E2` |

Review batch 35 N2: the statement has a `bracketCase` part; `bracketCaseKeepsPrimary_refuted`
settles it on its own, and `guaranteeCaseKeepsPrimary_refuted` settles the `guaranteeCase` part.

The fixed twin (not Cats Effect code; namespace 166, decision 101) is `IO.scala:527` with the call
under `IO.defer`: `case e => IO.defer(finalizer(Outcome.errored(e))).reportError`. The environment
`fixEnv` runs the `onError` handler closure `Bracket.BLam.gcOnError k` that way (`IO.defer(x)` =
`IO.unit.flatMap(_ => x)`: a throw of the `flatMap` function is an error of the program, which
`.reportError` catches), and every other closure as the mirror. Same probe on the real library:
`reproducers/CE-0160/Repro.scala`.
-/

namespace CatsEffectInLean.Proofs.Phase8.FinalizerThrowRaise

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Model.Bracket
open CatsEffectInLean.Props.Phase8.FinalizerThrowRaise

/-- `E1`, the error of the source. -/
def e1 : Err := { code := 21 }
/-- `E2`, the error of the finalizer. -/
def e2 : Err := { code := 22 }

/-- Is the argument `Outcome.errored(_)`? -/
def isErr : Val → Bool
  | .ocErrored _ => true
  | .pair _ (.ocErrored _) => true
  | _ => false

/-- User code by `id / 2` and "the argument is `Errored`". -/
def userR : Nat → Bool → UserResult
  | 1, true => { out := .throw e2 }
  | 1, false => { out := .prog (.pure .unit) }
  | 2, true => { out := .prog (.error e2) }
  | 2, false => { out := .prog (.pure .unit) }
  | 3, _ => { out := .prog (.error e1) }
  | _, _ => { out := .throw { code := 0 } }

def user (id : Nat) (a : Val) (_ : View) : UserResult := userR (id / 2) (isErr a)

def ioOf : Val → IO
  | .nat 0 => .error e1
  | .nat 1 => .pure (.nat 7)
  | _ => .pure .unit

def disp (id : Nat) (a : Val) (v : View) : UserResult :=
  match BLam.ofId? id with
  | some l => call user ioOf l a v
  | none => user id a v

/-- The witness environment: the mirror on its ids, `user` on all other ids. -/
def env : UserEnv where
  call id a refs := disp id a { refs }
  callV := disp

theorem env_lib : LibEnv env ioOf := libEnv_of_dispatch env ioOf user (fun _ _ _ => rfl)

theorem callV_even (id : Nat) (hid : id % 2 = 0) (a : Val) (v : View) :
    env.callV id a v = userR (id / 2) (isErr a) := by
  show disp id a v = _
  simp [disp, BLam.ofId?_even hid, user]

/-- `io.guaranteeCase(k)`. -/
def gc (k : Nat) : IO := guaranteeCaseIO (.ext (.nat 0)) k

def obs (e : Err) (reps : List Err) : Obs := { summary := .done (.errored e), out := [], refs := [], reports := reps }

/-! ## Outcome sets -/

theorem throw_outcomes : outcomesPList {} counterMaskModel env 200 (gc 2) = some [obs e2 []] := by
  decide +kernel

theorem raise_outcomes : outcomesPList {} counterMaskModel env 200 (gc 4) = some [obs e1 [e2]] := by
  decide +kernel

/-- Wrong function: the kernel default `guaranteeCase` (`K/MonadCancel.scala:365-372`) swallows
the finalizer error without a report. -/
theorem kernel_raise_outcomes :
    outcomesPList {} counterMaskModel env 200 (defaultGuaranteeCaseIO (.ext (.nat 0)) 4) =
      some [obs e1 []] := by
  decide +kernel

/-- `IO.pure(7).bracketCase(use)(rel)` with `use` = id 6 (`_ => IO.raiseError(E1)`, review batch
35 N2): the release runs through `IO.bracketFull` (`IO.scala:1826-1830`) and `IO#guaranteeCase`
with the finalizer `release(a, _)` (`BLam.relA`). -/
def bc (rel : Nat) : IO := bracketCaseIO (.ext (.nat 1)) 6 rel

theorem bc_throw_outcomes : outcomesPList {} counterMaskModel env 200 (bc 2) = some [obs e2 []] := by
  decide +kernel

theorem bc_raise_outcomes : outcomesPList {} counterMaskModel env 200 (bc 4) = some [obs e1 [e2]] := by
  decide +kernel

/-! ## Well-formedness of the witness -/

theorem isErr_rnVal (σ : WF.PollRen) (a : Val) : isErr (WF.rnVal σ a) = isErr a := by
  cases a with
  | pair x y => cases y <;> rfl
  | _ => rfl

theorem userR_ok (n : Nat) (b : Bool) (R : Handle → Prop) (v : View) :
    WF.ResultOK lib R v (userR n b) := by
  match n, b with
  | 1, true | 1, false | 2, true | 2, false | 3, _ =>
    simp [userR, WF.ResultOK, WF.EffectsOK, WF.OutOK, WF.progOK, Val.handles]
  | 0, _ | _ + 4, _ => simp [userR, WF.ResultOK, WF.EffectsOK, WF.OutOK]

theorem userR_rn (σ : WF.PollRen) (n : Nat) (b : Bool) : WF.rnResult σ (userR n b) = userR n b := by
  match n, b with
  | 1, true | 1, false | 2, true | 2, false | 3, _ | 0, _ | _ + 4, _ => rfl

theorem noPoll_of_all {k : Nat} (h : (cloOfId k).all (fun c => !WF.hasPoll c) = true) :
    ∀ c, cloOfId k = some c → WF.hasPoll c = false := by
  intro c hc
  rw [hc] at h
  simpa using h

theorem env_opaque : WF.PollOpaque env := by
  intro σ _ id hid arg v
  have hid' : WF.rnId σ id % 2 = 0 := by rw [WF.rnId_mod_two]; exact hid
  rw [callV_even _ hid', callV_even _ hid, isErr_rnVal, userR_rn]
  by_cases hk : id ∈ [2, 4, 6]
  · have hnp : ∀ c, cloOfId id = some c → WF.hasPoll c = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl <;> exact noPoll_of_all (by decide +kernel)
    rw [WF.rnId_of_noPoll σ id hnp]
  · have hother : ∀ j, j % 2 = 0 → j ∉ [2, 4, 6] → userR (j / 2) = fun _ => { out := .throw { code := 0 } } := by
      intro j hj hjk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hjk
      funext b
      obtain h | h | h : j / 2 = 0 ∨ (j / 2 = 1 ∨ j / 2 = 2 ∨ j / 2 = 3) ∨ 4 ≤ j / 2 := by omega
      · rw [h]; rfl
      · omega
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h
        rw [hm, show 4 + m = m + 4 by omega]; cases b <;> rfl
    have hk' : WF.rnId σ id ∉ [2, 4, 6] := by
      intro hm
      have hnp : ∀ c, cloOfId (WF.rnId σ id) = some c → WF.hasPoll c = false := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h <;> rw [h] <;> exact noPoll_of_all (by decide +kernel)
      exact hk (WF.eq_of_rnId_eq σ hnp rfl ▸ hm)
    rw [hother _ hid' hk', hother _ hid hk]

theorem calls (id : Nat) (hid : id % 2 = 0) (arg : Val) (v : View) : WF.CallOK lib [] env id arg v := by
  refine ⟨fun w _ => ?_, ?_⟩
  · rw [callV_even id hid, callV_even id hid]
  · rw [callV_even id hid]; exact userR_ok _ _ _ _

theorem wellFormed (p : IO) (hp : WF.progOK lib (fun h => ([] : List Handle).contains h) p = true) :
    WellFormed lib [] env p :=
  ⟨hp, fun id hid arg v => calls id hid arg v, env_opaque⟩

/-! ## The refutation -/

theorem failsWith_throw : FailsWith env 2 e1 e2 := fun v => Or.inl (callV_even 2 rfl _ v)
theorem failsWith_raise : FailsWith env 4 e1 e2 := fun v => Or.inr (callV_even 4 rfl _ v)
theorem canceledProg (k : Nat) (hk : k = 2 ∨ k = 4) : CanceledProg env k := by
  intro v
  rcases hk with rfl | rfl <;> exact ⟨.pure .unit, by rw [callV_even _ rfl]; rfl⟩

/-- CE-0160, `IO#guaranteeCase`: a finalizer that throws `E2` for `Errored(E1)` replaces `E1`, and
`E2` is not reported. -/
theorem guaranteeCaseKeepsPrimary_refuted : ¬ guaranteeCaseKeepsPrimary := by
  intro h
  have ho := (outcomesPList_sound {} counterMaskModel env throw_outcomes (obs e2 [])).2 (by simp)
  have := (h env ioOf (.nat 0) 2 e1 e2 env_lib rfl rfl rfl failsWith_throw (canceledProg 2 (Or.inl rfl))
    (wellFormed _ (by decide +kernel)) (wellFormed _ (by decide +kernel)) _ ho).1
  simp [obs, e1, e2] at this

theorem useRaises : UseRaises env 6 (.nat 7) e1 := fun v => callV_even 6 rfl _ v
theorem bcFailsWith_throw : FailsWithOn env 2 (.pair (.nat 7) (.ocErrored e1)) e2 :=
  fun v => Or.inl (callV_even 2 rfl _ v)
theorem bcFailsWith_raise : FailsWithOn env 4 (.pair (.nat 7) (.ocErrored e1)) e2 :=
  fun v => Or.inr (callV_even 4 rfl _ v)
theorem bcCanceledProg (rel : Nat) (hk : rel = 2 ∨ rel = 4) :
    ∀ v : View, ∃ p : IO, (env.callV rel (.pair (.nat 7) .ocCanceled) v).out = .prog p := by
  intro v
  rcases hk with rfl | rfl <;> exact ⟨.pure .unit, by rw [callV_even _ rfl]; rfl⟩
theorem userFnOK (id : Nat) (hk : id = 2 ∨ id = 4 ∨ id = 6) :
    Props.Phase8.GuaranteeCaseBracket.UserFnOK id := by
  rcases hk with rfl | rfl | rfl <;> exact ⟨rfl, by decide +kernel⟩

/-- CE-0160, `IO#bracketCase` (review batch 35 N2): `IO.pure(7).bracketCase(_ => IO.raiseError(E1))`
with a release that throws `E2` for `(a, Errored(E1))` ends in `Errored(E2)`, and `E2` is not
reported. -/
theorem bracketCaseKeepsPrimary_refuted : ¬ bracketCaseKeepsPrimary := by
  intro h
  have ho := (outcomesPList_sound {} counterMaskModel env bc_throw_outcomes (obs e2 [])).2 (by simp)
  have := (h env ioOf (.nat 1) (.nat 7) 6 2 e1 e2 env_lib rfl useRaises rfl rfl bcFailsWith_throw
    (bcCanceledProg 2 (Or.inl rfl)) (wellFormed _ (by decide +kernel))
    (userFnOK 6 (Or.inr (Or.inr rfl))) (userFnOK 2 (Or.inl rfl)) _ ho).1
  simp [obs, e1, e2] at this

/-- CE-0160: both parts are false (each is refuted above). The term uses both refutations, so the
axiom check of this registered theorem (`lake exe audit`, `collectAxioms`) also covers
`bracketCaseKeepsPrimary_refuted` (review batch 36 N4). -/
theorem finalizerErrorKeepsPrimary_refuted : ¬ finalizerErrorKeepsPrimary :=
  fun h => And.left (⟨guaranteeCaseKeepsPrimary_refuted h.1, bracketCaseKeepsPrimary_refuted h.2⟩ : False ∧ False)

/-- Witness (decision 53): the raise form meets every hypothesis and the conclusion (exact set). -/
theorem raise_sat :
    FailsWith env 4 e1 e2 ∧ CanceledProg env 4 ∧ WellFormed lib [] env (gc 4) ∧
    ∀ o, outcomesP {} counterMaskModel env (gc 4) o → o.summary = .done (.errored e1) ∧ e2 ∈ o.reports := by
  refine ⟨failsWith_raise, canceledProg 4 (Or.inr rfl), wellFormed _ (by decide +kernel), ?_⟩
  intro o ho
  rw [outcomesPList_sound {} counterMaskModel env raise_outcomes o] at ho
  simp only [List.mem_singleton] at ho
  subst ho
  simp [obs]

/-- Witness of the `bracketCase` part: the raise form of the release meets every hypothesis and
the conclusion (exact set). -/
theorem bc_raise_sat :
    UseRaises env 6 (.nat 7) e1 ∧ FailsWithOn env 4 (.pair (.nat 7) (.ocErrored e1)) e2 ∧
    WellFormed lib [] env (ioOf (.nat 1)) ∧
    ∀ o, outcomesP {} counterMaskModel env (bc 4) o → o.summary = .done (.errored e1) ∧ e2 ∈ o.reports := by
  refine ⟨useRaises, bcFailsWith_raise, wellFormed _ (by decide +kernel), ?_⟩
  intro o ho
  rw [outcomesPList_sound {} counterMaskModel env bc_raise_outcomes o] at ho
  simp only [List.mem_singleton] at ho
  subst ho
  simp [obs]

/-! ## Fixed twin (not Cats Effect code) -/

/-- Namespace of the fixed-twin closure (decision 101: 165–169 for track N10). -/
def fns : Nat := 166

/-- `_ => finalizer(Outcome.errored(e))` of `IO.defer(...)` (fixed twin). -/
def fixFnVal (k : Nat) (e : Err) : Val := cloVal fns 0 [.nat k, .err e]
def fixFn (k : Nat) (e : Err) : Fn := .user (2 * valToNat (fixFnVal k e) + 1)

/-- `case e => IO.defer(finalizer(Outcome.errored(e))).reportError` with `.onError` (`IO.scala:605-606`):
`IO.unit.flatMap(_ => finalizer(...)).reportError *> IO.raiseError(e)`. -/
def fixDisp (id : Nat) (a : Val) (v : View) : UserResult :=
  match BLam.ofId? id with
  | some (.gcOnError k) =>
    match a with
    | .err e => { out := .prog (.flatMap (reportIO (.flatMap (.pure .unit) (fixFn k e))) (BLam.raiseK e).fn) }
    | _ => illTyped
  | some l => call user ioOf l a v
  | none =>
    if isLibId id then
      match (cloOfId id).bind ofCloVal with
      | some (166, 0, [.nat k, .err e]) => callFn user ioOf k (.ocErrored e) v
      | _ => user id a v
    else user id a v

def fixEnv : UserEnv where
  call id a refs := fixDisp id a { refs }
  callV := fixDisp

theorem fixed_throw_outcomes : outcomesPList {} counterMaskModel fixEnv 200 (gc 2) = some [obs e1 [e2]] := by
  decide +kernel

theorem fixed_raise_outcomes : outcomesPList {} counterMaskModel fixEnv 200 (gc 4) = some [obs e1 [e2]] := by
  decide +kernel

/-- The fixed twin also fixes `IO#bracketCase` (its release runs through the same handler). -/
theorem fixed_bc_throw_outcomes : outcomesPList {} counterMaskModel fixEnv 200 (bc 2) = some [obs e1 [e2]] := by
  decide +kernel

theorem fixed_bc_raise_outcomes : outcomesPList {} counterMaskModel fixEnv 200 (bc 4) = some [obs e1 [e2]] := by
  decide +kernel

end CatsEffectInLean.Proofs.Phase8.FinalizerThrowRaise
