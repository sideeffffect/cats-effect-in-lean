import CatsEffectInLean.Props.Phase7.Hotswap

/-!
# `Hotswap`: common definitions of the kernel runs (Phase 7, track H)

The user environment `u` has no user function (every even id throws), and every user program of
the runs is `IO.pure(())` or `IO.cede` (`p`, `c`). `wf` proves `WellFormed` for such programs
(the dispatcher of `Props/Phase7/Hotswap.lean` passes an even id through all its levels to `u`).
Light: no kernel evaluation of the model here.
-/

namespace CatsEffectInLean.Proofs.Phase7.HotswapCommon

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Props.Phase7.Hotswap

/-- No user function: every user call throws. -/
def userR : UserResult := { out := .throw { code := 0 } }

def u : UserEnv := { call := fun _ _ _ => userR }

/-- `IO.pure(())`. -/
def p : IO := .pure .unit

/-- Three pure user programs (acquire, release and lease bodies). -/
def P3 : List IO := [p, p, p]

theorem isLibId_even {id : Nat} (hid : id % 2 = 0) : isLibId id = false := by
  simp [isLibId, hid]

/-- An even id goes through every level of the dispatcher to `u`. -/
theorem disp_even (as rels bs : List IO) (id : Nat) (hid : id % 2 = 0) (a : Val) (v : View) :
    ∀ fuel, Std.Hotswap.dispatch mkU (harness as rels bs u) fuel id a v = userR
  | 0 => by
    simp [Std.Hotswap.dispatch, harness, HH.ofId?, isLibId_even hid, u]
  | n + 1 => by
    have h := disp_even as rels bs id hid a v n
    simp [Std.Hotswap.dispatch, Std.Hotswap.HL.ofId?, Semaphore.SL.ofId?, Bracket.BLam.ofId?,
      ResourceUse.uDisp, ResourceUse.ULam.ofId?, Race.ofId?, isLibId_even hid, h]

theorem callV_even (as rels bs : List IO) (id : Nat) (hid : id % 2 = 0) (a : Val) (v : View) :
    (env as rels bs u).callV id a v = userR :=
  disp_even as rels bs id hid a v _

/-- `WellFormed` for a closed program that calls no user code. -/
theorem wf (as rels bs : List IO) (q : IO)
    (hq : WF.progOK hsLib (fun h => ([] : List Handle).contains h) q = true) :
    WellFormed hsLib [] (env as rels bs u) q := by
  refine ⟨hq, fun id hid arg v => ⟨fun w _ => ?_, ?_⟩, ?_⟩
  · rw [callV_even as rels bs id hid, callV_even as rels bs id hid]
  · rw [callV_even as rels bs id hid]; simp [userR, WF.ResultOK, WF.EffectsOK, WF.OutOK]
  · refine WF.pollOpaque_of_const (env as rels bs u) (fun _ => userR) [] userR
      (fun id arg v hid => callV_even as rels bs id hid arg v) (by decide) (fun _ _ _ => rfl) ?_ (fun _ _ => rfl)
    intro σ _ k hk
    simp at hk

theorem allWF_P3 : AllWF P3 P3 P3 u := by
  intro q hq
  simp [P3] at hq
  subst hq
  exact wf P3 P3 P3 p (by decide)

theorem pure_P3 : ∀ q ∈ P3 ++ P3 ++ P3, IsPure q := by
  intro q hq
  simp [P3, p] at hq
  exact ⟨.unit, hq⟩

/-- `IO.cede` lease bodies (the lease yields while it is open). -/
def C3 : List IO := [.cede, .cede, .cede]

theorem allWF_C3 : AllWF P3 P3 C3 u := by
  intro q hq
  simp [P3, C3] at hq
  rcases hq with hq | hq <;> subst hq
  · exact wf P3 P3 C3 p (by decide)
  · exact wf P3 P3 C3 .cede (by decide)

/-- The run of the kernel facts: fuel 900 (every run below halts earlier), the FIFO schedule. -/
def runK (kind : Nat) (bs : List IO) (fs : List (List Op)) (late : List Op) (v : Nat) : Sched CounterMask :=
  run kind P3 P3 bs fs [] late u 900 [] v

/-- A run that stops with an outcome other than `Succeeded(())` refutes statement 6 for `v`. -/
theorem seq_break_h {v kind : Nat} {ops : List Op} {h : Summary} (hk : kind ≤ 3)
    (hh : (runK kind P3 [ops] [] v).halt = some h) (hne : h ≠ .done (.succeeded .unit)) :
    ¬ hsSeqSpecV v := fun hs => hne (hs u kind P3 P3 P3 ops allWF_P3 hk pure_P3 900 [] h hh).1

/-- A run that stops with a log other than `seqLog` refutes statement 6 for `v`. -/
theorem seq_break_l {v kind : Nat} {ops : List Op} {h : Summary} {L : List Val} (hk : kind ≤ 3)
    (hh : (runK kind P3 [ops] [] v).halt = some h) (hl : logS (runK kind P3 [ops] [] v) = L)
    (hne : L ≠ seqLog kind ops) : ¬ hsSeqSpecV v := fun hs =>
  hne (hl ▸ (hs u kind P3 P3 P3 ops allWF_P3 hk pure_P3 900 [] h hh).2)

/-- A run whose log has a lease flag refutes statement 3 for `v` (lease bodies `IO.cede`). -/
theorem lease_break_l {v kind : Nat} {fs : List (List Op)} {L : List Val}
    (hl : logS (runK kind C3 fs [] v) = L)
    (hf : (L.contains (.nat 900) || L.contains (.nat 901)) = true) : ¬ hsLeaseSafeV v := by
  intro h
  obtain ⟨h1, h2⟩ := h u kind P3 P3 C3 fs [] [] allWF_C3 900 []
  simp only [runK] at hl
  rw [hl] at h1 h2
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hf
  rcases hf with hf | hf
  · exact h1 hf
  · exact h2 hf

/-- A run that stops with an outcome other than `Succeeded(())` refutes statement 4 for `v`. -/
theorem dead_break_h {v kind : Nat} {fs : List (List Op)} {late : List Op} {h : Summary} (hk : kind ≤ 3)
    (hh : (runK kind P3 fs late v).halt = some h) (hne : h ≠ .done (.succeeded .unit)) :
    ¬ hsNoDeadlockV v := fun hs => hne (hs u kind P3 P3 P3 fs [] late allWF_P3 hk pure_P3 900 [] h hh).1

/-! ## Chunks of a run (kernel memory, decision 55)

One `decide +kernel` over a whole run needs up to 10 GB. So a run is checked in chunks, as track
P7D does it (`DispatcherCommon`): the state after `a` micro-steps is written out as a literal
(generated from `Repr`), one kernel check shows that the run reaches it, and the next chunk starts
from it. -/

section
variable {M : Type} (cfg : Config) (mm : MaskModel M) (e : UserEnv)

theorem runP_halted : ∀ (fuel : Nat) (cs : List PChoice) (s : Sched M), s.halt.isSome →
    runSchedStateP cfg mm e fuel cs s = s
  | 0, _, _, _ => rfl
  | fuel + 1, cs, s, h => by
    cases hs : s.halt with
    | none => simp [hs] at h
    | some _ => simp [runSchedStateP, hs]

theorem runP_add : ∀ (a b : Nat) (cs : List PChoice) (s : Sched M),
    runSchedStateP cfg mm e (a + b) cs s =
      runSchedStateP cfg mm e b (cs.drop a) (runSchedStateP cfg mm e a cs s)
  | 0, b, cs, s => by simp [runSchedStateP]
  | a + 1, b, cs, s => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    cases hs : s.halt with
    | some _ =>
      simp only [runSchedStateP, hs]
      exact (runP_halted cfg mm e b _ s (by simp [hs])).symm
    | none =>
      simp only [runSchedStateP, hs]
      rw [runP_add a b cs.tail]
      cases cs <;> simp

end

/-- `runK` as a run of the scheduler (the form the chunks rewrite). -/
theorem runK_eq (kind : Nat) (bs : List IO) (fs : List (List Op)) (late : List Op) (v : Nat) :
    runK kind bs fs late v = runSchedStateP {} counterMaskModel (env P3 P3 bs u) 900 []
      (Sched.init counterMaskModel (prog kind fs [] late v)) := rfl

end CatsEffectInLean.Proofs.Phase7.HotswapCommon
