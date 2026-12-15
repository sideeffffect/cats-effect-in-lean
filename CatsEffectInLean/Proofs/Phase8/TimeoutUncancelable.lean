import CatsEffectInLean.Props.Phase8.TimeoutUncancelable

/-!
# `timeoutTo` of an uncancelable source: refutation (CE-0143), witness, wrong function

## Refutation (`timeoutToUncancelableNoFallback_refuted`)

Input: user body function id `2` is `_ => IO.unit` (`body = IO.unit`), duration `d = 0`, so the
root is `IO.ref(0).flatMap(t => IO.uncancelable(_ => IO.unit).timeoutTo(0, t.set(1)))`.

Schedule `pick 0, pick 1, pick 1, pick 1`, then FIFO (fiber ids: `f0` root, `f1` = the source
racer `fiberA`, `f2` = the `sleep` racer `fiberB`):

1. `f0`: allocates the token, enters `poll(racePair(src, IO.sleep(0)))`; `RacePair` makes `f1`
   and `f2` and puts both in the ready list (`IOFiber.scala:911-950`); `f0` suspends in `Get`.
2. `f2` (ready index 1): `IO.sleep(0)` is `IO.cede` (`IOFiber.scala:959`, `:979`): `f2` goes
   back to the ready list.
3. `f2` again: it completes `Succeeded(())`; its race callback resumes `f0` (`Right`).
4. `f0`: `f.cancel` of `f1`. `f1` has not run yet: it is not suspended, so the canceller sets
   `canceled` and joins (`IOFiber.scala:142-195`).
5. `f1` (FIFO): `execR` sees `canceled` and completes `Canceled` at once
   (`IOFiber.scala:1386-1389`); `IO.uncancelable` never ran.
6. `f0`: `f.join` gives `Canceled`, so `oc.fold(fallback, ...)` evaluates the fallback
   (`IO.scala:855-856`): the token becomes `1`.

The root ends `Succeeded(())` with the token `1`. All hypotheses hold (`w_henv`, `w_wf`).

## Ordinary inputs (`d > 0`): witness and wrong function

`timeoutToUncancelableNoFallbackPos` stays open. Witness (`pos_satisfiable`): body `IO.sleep(5)`,
`d = 1`: all hypotheses hold; on the FIFO schedule the timer of `d` fires first, `f.cancel`
waits for the masked source, and the token stays `0` (`pos_run`). Wrong function
(`wrong_breaks`): a `timeoutTo` that evaluates the fallback when the timer wins, without
`f.cancel *> f.join` (`IO.scala:856`; the `timeoutAndForget` shape), writes the token on the same
input and schedule.
-/

namespace CatsEffectInLean.Proofs.Phase8.TimeoutUncancelable

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Props.Phase8.TimeoutUncancelable

/-- An illegal call (never reached in a well-typed run). -/
def bad : UserResult := { out := .throw { code := 999999, kind := .fatal } }

/-- User code: id `2` is `_ => body`; every other even id throws error `0`. -/
def wR (body : IO) : Nat → UserResult
  | 1 => { out := .prog body }
  | _ => { out := .throw { code := 0 } }

/-- Dispatch with timeout closure semantics `tcall` (the mirror, or a wrong variant). -/
def dispWith (tcall : Timeout.TLam → Val → View → UserResult) (body : IO)
    (id : Nat) (a : Val) (v : View) : UserResult :=
  match HLam.ofId? id with
  | some l => HLam.call l a v
  | none =>
    if isLibId id then
      match (cloOfId id).bind ofCloVal with
      | some (k, tag, fs) =>
        if k == Timeout.ns then
          match Timeout.TLam.ofFields tag fs with
          | some t => tcall t a v
          | none => bad
        else bad
      | none => bad
    else wR body (id / 2)

/-- The environment with timeout semantics `tcall`. -/
def envWith (tcall : Timeout.TLam → Val → View → UserResult) (body : IO) : UserEnv where
  call id a refs := dispWith tcall body id a { refs }
  callV := dispWith tcall body

/-- `HEnv` with timeout semantics `tcall`. -/
def HEnv' (env : UserEnv) (tcall : Timeout.TLam → Val → View → UserResult) : Prop :=
  (∀ (l : HLam) (arg : Val) (v : View), env.callV l.id arg v = HLam.call l arg v) ∧
  (∀ (l : Timeout.TLam) (arg : Val) (v : View), env.callV (tlamId l) arg v = tcall l arg v)

/-- The witness environment: the mirror. -/
def wEnv (body : IO) : UserEnv := envWith (Timeout.call srcIO) body

theorem hlam_ofId (l : HLam) : HLam.ofId? l.id = some l := by
  have hc := WF.cloOfId_libFn l.toVal
  cases l <;> simp_all [HLam.ofId?, HLam.id, isLibId, HLam.toVal, ofCloVal_cloVal,
    HLam.ofFields] <;> omega

theorem tlam_ofId (l : Timeout.TLam) : HLam.ofId? (tlamId l) = none := by
  have hc := WF.cloOfId_libFn l.toVal
  cases l <;> simp_all [HLam.ofId?, tlamId, isLibId, Timeout.TLam.toVal, ofCloVal_cloVal, hns,
    Timeout.ns] <;> omega

theorem w_henv (tcall : Timeout.TLam → Val → View → UserResult) (body : IO) :
    HEnv' (envWith tcall body) tcall := by
  refine ⟨fun l arg v => ?_, fun l arg v => ?_⟩
  · show dispWith tcall body l.id arg v = _
    simp [dispWith, hlam_ofId]
  · show dispWith tcall body (tlamId l) arg v = _
    have hc := WF.cloOfId_libFn l.toVal
    have hodd : isLibId (tlamId l) = true := by simp [tlamId, isLibId]
    simp only [dispWith, tlam_ofId, hodd, ite_true]
    simp only [tlamId] at hc ⊢
    rw [hc]
    cases l <;> simp [Timeout.TLam.toVal, ofCloVal_cloVal, Timeout.TLam.ofFields]

theorem w_even (tcall : Timeout.TLam → Val → View → UserResult) (body : IO) (id : Nat)
    (hid : id % 2 = 0) (a : Val) (v : View) : (envWith tcall body).callV id a v = wR body (id / 2) := by
  show dispWith tcall body id a v = _
  have h1 : HLam.ofId? id = none := by simp [HLam.ofId?, isLibId, hid]
  have h2 : isLibId id = false := by simp [isLibId, hid]
  simp [dispWith, h1, h2]

theorem captured2 (mem : Handle → Bool) : WF.capOK tlib mem 2 = true :=
  WF.capOK_of_none _ _ _ (by decide)

theorem wR_ok (body : IO) (hb : ∀ mem, WF.progOK tlib mem body = true) (n : Nat) (R : Handle → Prop)
    (v : View) : WF.ResultOK tlib R v (wR body n) := by
  match n with
  | 1 => simp [wR, WF.ResultOK, WF.EffectsOK, WF.OutOK, hb]
  | 0 | _ + 2 => simp [wR, WF.ResultOK, WF.EffectsOK, WF.OutOK]

theorem w_wf (tcall : Timeout.TLam → Val → View → UserResult) (body : IO)
    (hb : ∀ mem, WF.progOK tlib mem body = true)
    (hfix : ∀ σ : WF.PollRen, (∀ s, (σ 0 s).1 = 0) → WF.rnResult σ (wR body 1) = wR body 1)
    (p : IO) (hp : WF.progOK tlib (fun h => ([] : List Handle).contains h) p = true) :
    WellFormed tlib [] (envWith tcall body) p := by
  refine ⟨hp, fun id hid arg v => ⟨fun w _ => ?_, ?_⟩, ?_⟩
  · rw [w_even _ _ id hid, w_even _ _ id hid]
  · rw [w_even _ _ id hid]; exact wR_ok _ hb _ _ _
  · refine WF.pollOpaque_of_const (envWith tcall body) (fun id => wR body (id / 2)) [2]
      { out := .throw { code := 0 } } (fun id arg v hid => w_even _ _ id hid arg v)
      (by decide +kernel) ?_ ?_ (fun _ _ => rfl)
    · intro id hid hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      obtain h | h : id / 2 = 0 ∨ 2 ≤ id / 2 := by omega
      · simp only [h]; rfl
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
        simp only [hk, show 2 + k = k + 2 by omega]; rfl
    · intro σ hσ k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      subst hk; exact hfix σ hσ

/-- The counterexample observation: the fallback wrote the token. -/
def cxObs : Obs := { summary := .done (.succeeded .unit), out := [], refs := [.nat 1], reports := [] }

theorem cx_run :
    runObs {} counterMaskModel (wEnv (.pure .unit)) 100 [.pick 0, .pick 1, .pick 1, .pick 1] (root 2 0)
      = some cxObs := by
  decide +kernel

/-- **CE-0143.** -/
theorem timeoutToUncancelableNoFallback_refuted : ¬ timeoutToUncancelableNoFallback := by
  intro h
  have := h (wEnv (.pure .unit)) 2 (.pure .unit) 0 cxObs (w_henv _ _) rfl
    (fun a v => w_even _ _ 2 rfl a v)
    (w_wf _ _ (fun _ => rfl) (fun _ _ => rfl) _ (by decide +kernel))
    ⟨100, _, by decide, cx_run⟩
  simp [cxObs] at this

/-- The positive-duration witness observation: the token stays `0`. -/
def posObs : Obs := { summary := .done (.succeeded .unit), out := [], refs := [.nat 0], reports := [] }

theorem pos_run : runObs {} counterMaskModel (wEnv (.sleep 5)) 200 [] (root 2 1) = some posObs := by
  decide +kernel

/-- Satisfiability of `timeoutToUncancelableNoFallbackPos` (decision 53). -/
theorem pos_satisfiable :
    0 < 1 ∧ HEnv (wEnv (.sleep 5)) ∧ (2 : Nat) % 2 = 0 ∧ IOI.Lam.constProg (wEnv (.sleep 5)) 2 (.sleep 5) ∧
      WellFormed tlib [] (wEnv (.sleep 5)) (root 2 1) ∧
      outcomes {} counterMaskModel (wEnv (.sleep 5)) (root 2 1) posObs :=
  ⟨by decide, w_henv _ _, rfl, fun a v => w_even _ _ 2 rfl a v,
    w_wf _ _ (fun _ => rfl) (fun _ _ => rfl) _ (by decide +kernel), ⟨200, [], by simp, pos_run⟩⟩

/-- A wrong `timeoutTo`: when the timer wins it evaluates the fallback at once, without
`f.cancel *> f.join` (`IO.scala:856`). -/
def wrongCall (l : Timeout.TLam) (a : Val) (v : View) : UserResult :=
  match l, a with
  | .sel fb d _ _, .right (.pair (.fiber _) _) => { out := .prog (Timeout.fallbackOf srcIO fb d) }
  | _, _ => Timeout.call srcIO l a v

def wrongObs : Obs := { summary := .done (.succeeded .unit), out := [], refs := [.nat 1], reports := [] }

/-- The wrong function writes the token on the witness input (`d = 1`, FIFO schedule), so the
conclusion of `timeoutToUncancelableNoFallbackPos` fails for it. -/
theorem wrong_breaks :
    runObs {} counterMaskModel (envWith wrongCall (.sleep 5)) 200 [] (root 2 1) = some wrongObs := by
  decide +kernel

end CatsEffectInLean.Proofs.Phase8.TimeoutUncancelable
