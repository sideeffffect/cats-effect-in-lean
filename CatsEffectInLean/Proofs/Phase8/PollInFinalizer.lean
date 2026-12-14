import CatsEffectInLean.Props.Phase6.Bracket
import CatsEffectInLean.Proofs.Phase6.BracketWitness

/-!
# CE-0140: a `poll` inside a finalizer skips the remaining finalizers (Phase 8, track E)

Phase 8 candidate of decision 11 (escaped `poll`). User code (all user functions even):

* `k = 2`: `_ => IO.uncancelable(f4)`;
* `f4`: `poll => poll(IO.canceled).onCancel(poll(IO.unit))`: the finalizer applies the `poll` of
  its own region;
* `q = 6`: `_ => IO.unit`.

`IOFiber` at v3.7.1: the `uncancelable` gets mask id `masks + 1 = 1`
(`core/shared/src/main/scala/cats/effect/IOFiber.scala:562-563`); `poll(IO.canceled)` unmasks
(`:593-594`), `IO.canceled` finalizes (`:532-536`); `prepareFiberForCancelation` masks with
`masks += 1` (`:1145`), so `masks = 1` again and the finalizer's `poll` matches (`:593`). The fiber
is unmasked and canceled, so the next run-loop iteration calls `prepareFiberForCancelation(null)`
again (`:242-244`), which pops the next finalizer and drops the current one (`:1133-1149`); with
no finalizer left it ends the fiber (`:1150-1162`). The finalizer of the enclosing `guarantee`
(or the release of the enclosing `bracket`) never runs. Scaladoc of `uncancelable`
(`kernel/shared/src/main/scala/cats/effect/kernel/MonadCancel.scala:259-262`): "Polling in the
wrong order" is a no-op; the finalizer region is inside the region of the `poll`.

Refuted statements (the registered ones, unchanged): `guaranteeFinalizerOnce` and
`bracketReleaseOnce` (`Props/Phase6/Bracket.lean`). The run: child picks, one preemption, the
parent cancels and joins. Fixed twin: `Proofs/Phase8/PollInFinalizerFixed.lean` (the spec mask
model, fresh mask ids).
-/

namespace CatsEffectInLean.Proofs.Phase8.PollInFinalizer

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Model.Bracket
open CatsEffectInLean.Props.Phase6.Bracket
open CatsEffectInLean.Proofs.Phase6.BracketWitness (exists_of_map)

/-- The user code, by `id / 2`. -/
def pR : Nat → Val → UserResult
  | 1, _ => { out := .prog (.uncancelable (.user 4)) }
  | 2, .poll m p => { out := .prog (.onCancel (IO.applyPoll .canceled m p) (IO.applyPoll (.pure .unit) m p)) }
  | 3, _ => { out := .prog (.pure .unit) }
  | _, _ => { out := .throw { code := 0 } }

def pu : UserEnv where
  call id a _ := pR (id / 2) a

theorem henv_even (a0 : IO) (id : Nat) (hid : id % 2 = 0) (a : Val) (v : View) :
    (henv a0 pu).callV id a v = pR (id / 2) a := by
  have h1 : HLam.ofId? id = none := by simp [HLam.ofId?, Codec.isLibId, hid]
  show hdispatch a0 pu id a v = _
  simp [hdispatch, h1, BLam.ofId?_even hid]; rfl

theorem rnIO_applyPoll (σ : WF.PollRen) (hσ : ∀ s, (σ 0 s).1 = 0) (io : IO) (m p : Nat) :
    WF.rnIO σ (IO.applyPoll io m p) = IO.applyPoll (WF.rnIO σ io) (σ m p).1 (σ m p).2 := by
  by_cases hm : m = 0
  · subst hm; simp [IO.applyPoll, hσ]
  · simp [IO.applyPoll, hm, WF.rnIO]

theorem pR_rn (σ : WF.PollRen) (hσ : ∀ s, (σ 0 s).1 = 0) (n : Nat) (a : Val) :
    pR n (WF.rnVal σ a) = WF.rnResult σ (pR n a) := by
  match n with
  | 0 => rfl
  | 1 => simp [pR, WF.rnResult, WF.rnIO, WF.rnFn_user_of_all σ 4 (by decide +kernel)]
  | 2 =>
    cases a <;> simp [pR, WF.rnVal, WF.rnResult, WF.rnIO, rnIO_applyPoll σ hσ]
  | 3 => simp [pR, WF.rnResult, WF.rnIO, WF.rnVal]
  | _ + 4 => rfl

theorem small_none : ∀ j, j < 8 → cloOfId j = none := by decide +kernel

theorem rnId_small (σ : WF.PollRen) (id : Nat) (h : id / 2 < 4) : WF.rnId σ id = id :=
  WF.rnId_of_noPoll σ id (by intro c hc; rw [small_none id (by omega)] at hc; cases hc)

theorem env_opaque (a0 : IO) : WF.PollOpaque (henv a0 pu) := by
  intro σ hσ id hid arg v
  have hid' : WF.rnId σ id % 2 = 0 := by rw [WF.rnId_mod_two]; exact hid
  rw [henv_even _ _ hid', henv_even _ _ hid]
  by_cases hs : id / 2 < 4
  · rw [rnId_small σ id hs]; exact pR_rn σ hσ _ _
  · have h' : ¬ WF.rnId σ id / 2 < 4 := by
      intro hlt
      have hj : ∀ c, cloOfId (WF.rnId σ id) = some c → WF.hasPoll c = false := by
        have : WF.rnId σ id < 8 := by omega
        intro c hc
        have hn : cloOfId (WF.rnId σ id) = none := small_none _ this
        rw [hn] at hc; cases hc
      exact hs (by rw [WF.eq_of_rnId_eq σ hj rfl]; exact hlt)
    obtain ⟨k, hk⟩ : ∃ k, id / 2 = k + 4 := ⟨id / 2 - 4, by omega⟩
    obtain ⟨k', hk'⟩ : ∃ k, WF.rnId σ id / 2 = k + 4 := ⟨WF.rnId σ id / 2 - 4, by omega⟩
    rw [hk, hk']; rfl

theorem pR_ok (n : Nat) (a : Val) (R : Handle → Prop) (v : View)
    (hR : ∀ h ∈ a.handles, R h) : WF.ResultOK lib R v (pR n a) := by
  match n with
  | 0 => simp [pR, WF.ResultOK, WF.EffectsOK, WF.OutOK]
  | 1 => simp [pR, WF.ResultOK, WF.EffectsOK, WF.OutOK, WF.progOK, WF.fnOK,
      WF.capOK_of_none lib (WF.memOf R) 4 (by decide)]
  | 2 =>
    cases a with
    | poll m p =>
      have hp : R (.poll m p) := hR _ (by simp [Val.handles])
      by_cases hm : m = 0
      · subst hm; simp [pR, IO.applyPoll, WF.ResultOK, WF.EffectsOK, WF.OutOK, WF.progOK, WF.subA, Val.handles]
      · simp [pR, IO.applyPoll, hm, WF.ResultOK, WF.EffectsOK, WF.OutOK, WF.progOK, WF.memOf, hp, WF.subA, Val.handles]
    | _ => simp [pR, WF.ResultOK, WF.EffectsOK, WF.OutOK]
  | 3 => simp [pR, WF.ResultOK, WF.EffectsOK, WF.OutOK, WF.progOK, Val.handles]
  | _ + 4 => simp [pR, WF.ResultOK, WF.EffectsOK, WF.OutOK]

theorem wf (a0 p : IO) (hp : WF.progOK lib (fun h => ([] : List Handle).contains h) p = true) :
    WellFormed lib [] (henv a0 pu) p := by
  refine ⟨hp, fun id hid arg v => ⟨fun w _ => ?_, ?_⟩, env_opaque a0⟩
  · rw [henv_even a0 id hid, henv_even a0 id hid]
  · rw [henv_even a0 id hid]
    exact pR_ok _ _ _ _ fun h hh =>
      WF.avail_of_mem ((WF.memOf_eq _ _).mpr (WF.reach_of_mem (by simp [hh])))

/-- The schedule: four picks, one preemption, then picks (found with `runObsP`). -/
def cs : List PChoice := List.replicate 4 (.pick 0) ++ [.preempt] ++ List.replicate 300 (.pick 0)

/-- The bad run: `fa` started (`markS` once), the finalizer never ran, the child canceled. -/
def badCase (o : Obs) : Bool :=
  o.summary == .done (.succeeded .ocCanceled) && count o 0 == 1 && count o 1 == 0

theorem finRun : (runObsP {} counterMaskModel (henv (.pure .unit) pu) 400 cs (harness 1 2 6)).map badCase
    = some true := by decide +kernel

/-- The bracket run: acquire `IO.pure(5)` completed (`markA` once), release never ran. -/
theorem relRun : (runObsP {} counterMaskModel (henv (.pure (.nat 5)) pu) 400 cs (harness 0 2 6)).map badCase
    = some true := by decide +kernel

/-- CE-0140: the `guarantee` finalizer does not run although `fa` started, when user code in `fa`
applies a `poll` inside its own finalizer. -/
theorem guaranteeFinalizerOnce_refuted : ¬ guaranteeFinalizerOnce := by
  intro h
  obtain ⟨o, ho, hb⟩ := exists_of_map finRun
  simp only [badCase, Bool.and_eq_true, beq_iff_eq] at hb
  have := h pu 2 6 rfl rfl (wf _ _ (by decide +kernel)) o ⟨400, cs, ho⟩ ⟨_, hb.1.1⟩
  omega

/-- CE-0140: the `bracket` release does not run although acquire completed, when `use` applies a
`poll` inside its own finalizer. -/
theorem bracketReleaseOnce_refuted : ¬ bracketReleaseOnce := by
  intro h
  obtain ⟨o, ho, hb⟩ := exists_of_map relRun
  simp only [badCase, Bool.and_eq_true, beq_iff_eq] at hb
  have := h pu (.pure (.nat 5)) 2 6 rfl rfl (wf _ _ (by decide +kernel)) o ⟨400, cs, ho⟩ ⟨_, hb.1.1⟩
  omega

end CatsEffectInLean.Proofs.Phase8.PollInFinalizer
