import CatsEffectInLean.Props.Phase7.MapRef

/-!
# `MapRef`: Boolean checks of single runs and the lemmas that turn them into refutations (Phase 7, track M)

`seqBad` / `nluBad` evaluate one run (`decide +kernel` in the witness and battery modules) and
`breaks_of_*` turn a `true` into `¬ statement`. Default build (no kernel runs here).
-/

namespace CatsEffectInLean.Proofs.Phase7.MapRefDefs

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.MapRef

/-! ## Statements 1 and 2 -/

/-- The run of script `ops` halts with another result or trace than `seqSpec` (FIFO schedule). -/
def seqBad (v f n : Nat) (init : List (Nat × Nat)) (ops : List SOp) (fuel : Nat) : Bool :=
  match seqSpec (initSt f init) ops with
  | some (t, _) =>
    let s := runOn envB (seqProg f n init ops v) fuel []
    match s.halt with
    | some h => !(h == .done (.succeeded .unit) && outOf s == t)
    | none => false
  | none => false

/-- The run of script `ops` halts as the specification says (variant `v`). -/
def seqGood (v f n : Nat) (init : List (Nat × Nat)) (ops : List SOp) (fuel : Nat) : Bool :=
  match seqSpec (initSt f init) ops with
  | some (t, _) =>
    let s := runOn envB (seqProg f n init ops v) fuel []
    s.halt == some (.done (.succeeded .unit)) && outOf s == t
  | none => false

theorem seq_conclusion_of_bad {P : Prop} (v f n : Nat) (init : List (Nat × Nat)) (ops : List SOp)
    (fuel : Nat) (hb : seqBad v f n init ops fuel = true)
    (h : ∀ t fin, seqSpec (initSt f init) ops = some (t, fin) → ∀ hh,
      (runOn envB (seqProg f n init ops v) fuel []).halt = some hh →
      hh = .done (.succeeded .unit) ∧ outOf (runOn envB (seqProg f n init ops v) fuel []) = t) : P := by
  exfalso
  unfold seqBad at hb
  split at hb
  · rename_i t fin hs
    simp only at hb
    split at hb
    · rename_i hh hh'
      have := h t fin hs hh hh'
      simp [this.1, this.2] at hb
    · simp at hb
  · simp at hb

theorem breaks_of_seqBad (v f n : Nat) (init : List (Nat × Nat)) (ops : List SOp) (fuel : Nat)
    (hf : FacOK f n init) (hc : ∀ o ∈ ops, o.cross = false)
    (hb : seqBad v f n init ops fuel = true) : ¬ mrSeqSpecV v := fun h =>
  seq_conclusion_of_bad v f n init ops fuel hb fun t fin hs hh hh' =>
    h f n init ops t fin hf hc hs fuel [] hh hh'

theorem breaks2_of_seqBad (v f n : Nat) (init : List (Nat × Nat)) (ops : List SOp) (fuel : Nat)
    (hf : FacOK f n init) (hb : seqBad v f n init ops fuel = true) : ¬ mrAccessKeyIndepV v := fun h =>
  seq_conclusion_of_bad v f n init ops fuel hb fun t fin hs hh hh' =>
    h f n init ops t fin hf hs fuel [] hh hh'

/-! ## Statement 3 -/

/-- The conclusion of statement 3 for one run, as a Boolean (`true`: it holds or the run did not stop). -/
def nluOk (a0 : Nat) (us : List IncUse) (as : List Act) (s : Sched CounterMask) : Bool :=
  match s.halt with
  | some (.done (.succeeded (.some (.nat fin)))) =>
    decide (a0 + okJoined us as ≤ fin) && decide (fin ≤ a0 + okOps us)
  | some _ => false
  | none => true

/-- A run of statement 3 that stops and breaks the conclusion. -/
def nluBad (v f n k a0 : Nat) (us : List IncUse) (as : List Act) (fuel : Nat) (cs : List PChoice) : Bool :=
  !nluOk a0 us as (runOn envN (nluProg f n k a0 us as v) fuel cs)

theorem breaks_of_nluBad (v f n k a0 : Nat) (us : List IncUse) (as : List Act) (fuel : Nat)
    (cs : List PChoice) (hf : f ≤ 8) (hn : 1 ≤ n) (hv : ∀ u ∈ us, u.valid = true)
    (he : AllEnded us.length as) (hb : nluBad v f n k a0 us as fuel cs = true) :
    ¬ mrNoLostUpdateV v := by
  intro h
  unfold nluBad nluOk at hb
  split at hb
  · rename_i fin hh
    obtain ⟨fin', hfin, hlo, hhi⟩ := h f n k a0 us as hf hn hv he fuel cs _ hh
    simp only [Summary.done.injEq, Outcome.succeeded.injEq, Val.some.injEq, Val.nat.injEq] at hfin
    subst hfin
    simp [hlo, hhi] at hb
  · rename_i hne hh
    obtain ⟨fin', hfin, -, -⟩ := h f n k a0 us as hf hn hv he fuel cs _ hh
    exact hne fin' hfin
  · simp at hb

end CatsEffectInLean.Proofs.Phase7.MapRefDefs
