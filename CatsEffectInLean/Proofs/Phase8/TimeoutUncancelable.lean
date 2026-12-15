import CatsEffectInLean.Props.Phase8.TimeoutUncancelable
import CatsEffectInLean.Proofs.IO.MonadCancelLaws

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

/-! ## Batch 8.8, track N3: the restated `.pos` (review batch 27 C2)

The conclusion is now `token 0 ∧ SourceOutcome`. The witness meets both parts (`pos_satisfiable`).
Three wrong `timeoutTo`s break `SourceOutcome` on one input (body `IO.pure(7)`, `d = 1`, FIFO):
`errCall` (always raises error 77), `unitCall` (returns `IO.unit`, never runs the source) and
`neverCall` (never returns). The source alone has exactly one root result there,
`Succeeded(7)` (`src7_summary`, for every fuel and every pick list), so each wrong result is not a
result of the source. All other hypotheses hold for the wrong environments (`HEnv'` with the wrong
closure semantics, `constProg`, `WellFormed`). The wrong function of batch 8.7 (`wrongCall`, no
`f.cancel *> f.join`) breaks the token part (`wrong_breaks`).
-/

/-- The source observation of the witness: `IO.uncancelable(_ => IO.sleep(5))` ends `Succeeded(())`. -/
theorem posSrc_run : runObs {} counterMaskModel (wEnv (.sleep 5)) 200 [] (rootSrc 2) = some posObs := by
  decide +kernel

/-- Satisfiability of the restated `timeoutToUncancelableNoFallbackPos` (decision 53): all
hypotheses and the conclusion on the witness observation. -/
theorem pos_satisfiable' :
    0 < 1 ∧ HEnv (wEnv (.sleep 5)) ∧ (2 : Nat) % 2 = 0 ∧ IOI.Lam.constProg (wEnv (.sleep 5)) 2 (.sleep 5) ∧
      WellFormed tlib [] (wEnv (.sleep 5)) (root 2 1) ∧
      outcomes {} counterMaskModel (wEnv (.sleep 5)) (root 2 1) posObs ∧
      posObs.refs[0]? = some (.nat 0) ∧ SourceOutcome (wEnv (.sleep 5)) 2 posObs ∧
      (PlainInput (wEnv (.sleep 5)) (.sleep 5) → isFatalOrUncaught posObs.summary = false) :=
  ⟨by decide, w_henv _ _, rfl, fun a v => w_even _ _ 2 rfl a v,
    w_wf _ _ (fun _ => rfl) (fun _ _ => rfl) _ (by decide +kernel), ⟨200, [], by simp, pos_run⟩,
    rfl, fun _ => ⟨posObs, ⟨200, [], by simp, posSrc_run⟩, rfl⟩, fun _ => rfl⟩

/-- The witness input is plain, so the third part is not vacuous on it. -/
theorem wR_plain (body : IO) (hb : plainIO body = true) (n : Nat) : plainOut (wR body n).out = true := by
  match n with
  | 1 => exact hb
  | 0 => rfl
  | _ + 2 => rfl

theorem w_plain (tcall : Timeout.TLam → Val → View → UserResult) (body : IO) (hb : plainIO body = true) :
    PlainInput (envWith tcall body) body :=
  ⟨hb, fun id a v hid => by rw [w_even _ _ id hid]; exact wR_plain body hb _⟩

theorem pos_plain : PlainInput (wEnv (.sleep 5)) (.sleep 5) := w_plain _ _ rfl

/-- The body of the wrong-function input. -/
abbrev b7 : IO := .pure (.nat 7)

/-- The only result of the source alone with body `IO.pure(7)`. -/
def src7Obs : Obs := { summary := .done (.succeeded (.nat 7)), out := [], refs := [.nat 0], reports := [] }

set_option maxHeartbeats 4000000 in
theorem src7_six (tcall : Timeout.TLam → Val → View → UserResult) :
    runObs {} counterMaskModel (envWith tcall b7) 6 [] (rootSrc 2) = some src7Obs := rfl

set_option maxHeartbeats 4000000 in
theorem src7_nil (tcall : Timeout.TLam → Val → View → UserResult) (fuel : Nat) :
    runObs {} counterMaskModel (envWith tcall b7) fuel [] (rootSrc 2) = none ∨
      runObs {} counterMaskModel (envWith tcall b7) fuel [] (rootSrc 2) = some src7Obs := by
  match fuel with
  | 0 | 1 | 2 | 3 | 4 | 5 => exact Or.inl rfl
  | 6 => exact Or.inr rfl
  | f + 7 => exact Or.inr rfl

set_option maxHeartbeats 4000000 in
theorem src7_pick (tcall : Timeout.TLam → Val → View → UserResult) (fuel : Nat) (r : List RChoice) :
    runObs {} counterMaskModel (envWith tcall b7) fuel (.pick 0 :: r) (rootSrc 2) = none ∨
      runObs {} counterMaskModel (envWith tcall b7) fuel (.pick 0 :: r) (rootSrc 2) = some src7Obs := by
  match fuel with
  | 0 | 1 | 2 | 3 | 4 | 5 => exact Or.inl rfl
  | 6 => exact Or.inr rfl
  | f + 7 => exact Or.inr rfl

/-- Every observation of the source alone (body `IO.pure(7)`) is `src7Obs`, for any closure
semantics of the timeout closures (the source alone calls none). -/
theorem src7_summary (tcall : Timeout.TLam → Val → View → UserResult) (o : Obs)
    (h : outcomes {} counterMaskModel (envWith tcall b7) (rootSrc 2) o) :
    o.summary = .done (.succeeded (.nat 7)) := by
  have hr := Proofs.IO.MonadCancelLaws.runs_of_nil_pick (envWith tcall b7) (rootSrc 2) src7Obs
    (src7_nil tcall) (src7_pick tcall)
  have := (Proofs.IO.MonadCancelLaws.outcomes_eq_of_runs {} counterMaskModel (envWith tcall b7)
    (rootSrc 2) src7Obs hr ⟨6, src7_six tcall⟩ o).1 h
  subst this; rfl

/-- A wrong `timeoutTo` that always raises error 77. -/
def errCall (l : Timeout.TLam) (a : Val) (v : View) : UserResult :=
  match l, a with
  | .body _ _ _, .poll _ _ => { out := .prog (.error { code := 77 }) }
  | _, _ => Timeout.call srcIO l a v

/-- A wrong `timeoutTo` that returns `IO.unit` and never runs the source. -/
def unitCall (l : Timeout.TLam) (a : Val) (v : View) : UserResult :=
  match l, a with
  | .body _ _ _, .poll _ _ => { out := .prog (.pure .unit) }
  | _, _ => Timeout.call srcIO l a v

/-- A wrong `timeoutTo` that never returns. -/
def neverCall (l : Timeout.TLam) (a : Val) (v : View) : UserResult :=
  match l, a with
  | .body _ _ _, .poll _ _ => { out := .prog Timeout.neverIO }
  | _, _ => Timeout.call srcIO l a v

def errObs : Obs := { summary := .done (.errored { code := 77 }), out := [], refs := [.nat 0], reports := [] }
def unitObs : Obs := { summary := .done (.succeeded .unit), out := [], refs := [.nat 0], reports := [] }
def neverObs : Obs := { summary := .blocked, out := [], refs := [.nat 0], reports := [] }

theorem errCall_run : runObs {} counterMaskModel (envWith errCall b7) 200 [] (root 2 1) = some errObs := by
  decide +kernel
theorem unitCall_run : runObs {} counterMaskModel (envWith unitCall b7) 200 [] (root 2 1) = some unitObs := by
  decide +kernel
theorem neverCall_run : runObs {} counterMaskModel (envWith neverCall b7) 200 [] (root 2 1) = some neverObs := by
  decide +kernel

/-- The wrong-function check of the restated statement: with the wrong closure semantics `tcall`,
all hypotheses hold on the input (`k = 2`, body `IO.pure(7)`, `d = 1`), and the observation `o`
breaks `SourceOutcome`. -/
def BreaksPos (tcall : Timeout.TLam → Val → View → UserResult) (o : Obs) : Prop :=
  HEnv' (envWith tcall b7) tcall ∧ IOI.Lam.constProg (envWith tcall b7) 2 b7 ∧
    WellFormed tlib [] (envWith tcall b7) (root 2 1) ∧
    outcomes {} counterMaskModel (envWith tcall b7) (root 2 1) o ∧
    ¬ SourceOutcome (envWith tcall b7) 2 o

theorem breaksPos_of_run (tcall : Timeout.TLam → Val → View → UserResult) (o : Obs)
    (hrun : runObs {} counterMaskModel (envWith tcall b7) 200 [] (root 2 1) = some o)
    (hres : isRootResult o.summary = true) (hne : resultKey o.summary ≠ .done (.succeeded (.nat 7))) :
    BreaksPos tcall o := by
  refine ⟨w_henv _ _, fun a v => w_even _ _ 2 rfl a v,
    w_wf _ _ (fun _ => rfl) (fun _ _ => rfl) _ (by decide +kernel), ⟨200, [], by simp, hrun⟩, ?_⟩
  intro h
  obtain ⟨o', ho', hs⟩ := h hres
  rw [src7_summary tcall o' ho'] at hs
  exact hne hs.symm

/-- "Always error" breaks the restated statement. -/
theorem errCall_breaks : BreaksPos errCall errObs :=
  breaksPos_of_run _ _ errCall_run rfl (by decide)

/-- "Never run the source" breaks the restated statement. -/
theorem unitCall_breaks : BreaksPos unitCall unitObs :=
  breaksPos_of_run _ _ unitCall_run rfl (by decide)

/-- "Never return" breaks the restated statement. -/
theorem neverCall_breaks : BreaksPos neverCall neverObs :=
  breaksPos_of_run _ _ neverCall_run rfl (by decide)

/-! ## Batch 8.9, track N4: the fatal part (review batch 28 C2)

A `timeoutTo` that always throws a fatal error (`fatalCall`) or always ends with an uncaught
exception (`uncaughtCall`: a `Local` whose function throws, `IOFiber.scala:1058-1063`) met the
first two parts, because `SourceOutcome` does not compare `fatal` and `uncaught` summaries. On
the input of `BreaksPos` (body `IO.pure(7)`, `d = 1`, FIFO), the input is plain (`w_plain`), all
other hypotheses hold, and the run ends `fatal` or `uncaught`: the third part fails. -/

/-- A wrong `timeoutTo` that always throws a fatal error (`VirtualMachineError` in Scala). -/
def fatalCall (l : Timeout.TLam) (a : Val) (v : View) : UserResult :=
  match l, a with
  | .body _ _ _, .poll _ _ => { out := .prog (.error { code := 78, kind := .fatal }) }
  | _, _ => Timeout.call srcIO l a v

/-- A wrong `timeoutTo` that always ends with an uncaught exception: a `Local` whose function
(user id `0`: throws error `0`) throws. -/
def uncaughtCall (l : Timeout.TLam) (a : Val) (v : View) : UserResult :=
  match l, a with
  | .body _ _ _, .poll _ _ => { out := .prog (.local (.user 0)) }
  | _, _ => Timeout.call srcIO l a v

def fatalObs : Obs := { summary := .fatal { code := 78, kind := .fatal }, out := [], refs := [.nat 0], reports := [] }
def uncaughtObs : Obs := { summary := .uncaught { code := 0 }, out := [], refs := [.nat 0], reports := [] }

theorem fatalCall_run : runObs {} counterMaskModel (envWith fatalCall b7) 200 [] (root 2 1) = some fatalObs := by
  decide +kernel
theorem uncaughtCall_run :
    runObs {} counterMaskModel (envWith uncaughtCall b7) 200 [] (root 2 1) = some uncaughtObs := by
  decide +kernel

/-- The wrong-function check of the third part: with the wrong closure semantics `tcall`, all
hypotheses hold on the input (`k = 2`, body `IO.pure(7)`, `d = 1`, `0 < d`), the input is plain,
and the observation `o` ends `fatal` or `uncaught`. -/
def BreaksFatal (tcall : Timeout.TLam → Val → View → UserResult) (o : Obs) : Prop :=
  HEnv' (envWith tcall b7) tcall ∧ IOI.Lam.constProg (envWith tcall b7) 2 b7 ∧
    WellFormed tlib [] (envWith tcall b7) (root 2 1) ∧
    outcomes {} counterMaskModel (envWith tcall b7) (root 2 1) o ∧
    PlainInput (envWith tcall b7) b7 ∧ isFatalOrUncaught o.summary = true

theorem breaksFatal_of_run (tcall : Timeout.TLam → Val → View → UserResult) (o : Obs)
    (hrun : runObs {} counterMaskModel (envWith tcall b7) 200 [] (root 2 1) = some o)
    (hf : isFatalOrUncaught o.summary = true) : BreaksFatal tcall o :=
  ⟨w_henv _ _, fun a v => w_even _ _ 2 rfl a v,
    w_wf _ _ (fun _ => rfl) (fun _ _ => rfl) _ (by decide +kernel), ⟨200, [], by simp, hrun⟩,
    w_plain _ _ rfl, hf⟩

/-- A `BreaksFatal` observation fails the conclusion of `timeoutToUncancelableNoFallbackPos`. -/
theorem breaksFatal_not_concl (tcall : Timeout.TLam → Val → View → UserResult) (o : Obs)
    (h : BreaksFatal tcall o) :
    ¬ (o.refs[0]? = some (.nat 0) ∧ SourceOutcome (envWith tcall b7) 2 o ∧
      (PlainInput (envWith tcall b7) b7 → isFatalOrUncaught o.summary = false)) := by
  intro ⟨_, _, hp⟩
  have := hp h.2.2.2.2.1
  rw [h.2.2.2.2.2] at this
  exact Bool.noConfusion this

/-- "Always throw a fatal error" breaks the statement. -/
theorem fatalCall_breaks : BreaksFatal fatalCall fatalObs :=
  breaksFatal_of_run _ _ fatalCall_run rfl

/-- "Always end with an uncaught exception" breaks the statement. -/
theorem uncaughtCall_breaks : BreaksFatal uncaughtCall uncaughtObs :=
  breaksFatal_of_run _ _ uncaughtCall_run rfl

/-- The mirror meets the restated conclusion on the same input (FIFO): the timer of `d = 1` is
not due before the source fiber runs, so the result is `Succeeded(7)`. -/
theorem mirror7_run : runObs {} counterMaskModel (wEnv b7) 200 [] (root 2 1) = some src7Obs := by
  decide +kernel

end CatsEffectInLean.Proofs.Phase8.TimeoutUncancelable
