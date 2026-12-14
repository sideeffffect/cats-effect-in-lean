import CatsEffectInLean.Proofs.Phase8.ACSeqDefs

/-!
# `std.AtomicCell.seqSpec`: from the segments to the statement (Phase 8 batch 8.4, track P3)

`Segs k`: the segment statements of one implementation (`k = 0`: `AsyncImpl`, `k = 1`:
`ConcurrentImpl`), proven by symbolic runs in `ACSeqK0.lean` and `ACSeqK1.lean`.
`acSeqSpec_of_segs : Segs 0 → Segs 1 → acSeqSpec` is the rest of the proof:

1. `stepSeg`: every operation `o` with `stepSpec a o = some (tt, a')` has a segment from the
   boundary before `o` to the boundary after it, with the new value `a'` and the trace `tt`
   (a case analysis of `stepSpec`).
2. The boundary predicate `B`: a boundary family whose trace so far, followed by the
   `seqSpec` trace of the rest, is the whole trace `t`, and the rest ends at `fin`.
3. `SingleFiber.halts_of_good` (the single-fiber schedule lemma, halt form).
-/

set_option Elab.async false

namespace CatsEffectInLean.Proofs.Phase8.ACSeq

open CatsEffectInLean.Model CatsEffectInLean.Props.Phase7.AtomicCell
open CatsEffectInLean.Proofs.Phase8.SingleFiber

/-- The segment statements of implementation `k`. -/
structure Segs (k : Nat) : Prop where
  initOf : ∀ (a : Nat) (ops : List SOp),
    RunF1 {} counterMaskModel envS (initFam counterMaskModel (seqProg k 0 (.nat a) ops)) (bnd k a ops [] [])
  initEmpty : ∀ (a : Nat) (ops : List SOp),
    RunF1 {} counterMaskModel envS (initFam counterMaskModel (seqProg k 1 (.nat a) ops)) (bnd k a ops [] [])
  endSeg : ∀ (a : Nat) (ds : List DeferredCell) (out : List Val),
    ∃ T, RunF1 {} counterMaskModel envS (bnd k a [] ds out) T ∧ ∀ rt g, EndDone a out (T rt g)
  getSeg : ∀ (a : Nat) (arg : Val) (rest : List SOp) (ds : List DeferredCell) (out : List Val),
    RunF1 {} counterMaskModel envS (bnd k a (⟨0, arg⟩ :: rest) ds out) (bnd k a rest ds (ansV (.right (.nat a)) :: out))
  setSeg : ∀ (a n : Nat) (rest : List SOp) (ds : List DeferredCell) (out : List Val),
    RunF1 {} counterMaskModel envS (bnd k a (⟨1, .nat n⟩ :: rest) ds out)
      (bnd k n rest (ds ++ [{ value := none }]) (ansV (.right .unit) :: out))
  getAndSetSeg : ∀ (a n : Nat) (rest : List SOp) (ds : List DeferredCell) (out : List Val),
    RunF1 {} counterMaskModel envS (bnd k a (⟨10, .nat n⟩ :: rest) ds out)
      (bnd k n rest (ds ++ [{ value := none }]) (ansV (.right (.nat a)) :: out))
  modSeg : ∀ (a n f : Nat), BH.ofId? f = some (.modP n) → ¬ (Codec.isLibId f = true) →
    ∀ (rest : List SOp) (ds : List DeferredCell) (out : List Val),
    RunF1 {} counterMaskModel envS (bnd k a (⟨2, .fn f⟩ :: rest) ds out)
      (bnd k (a + n) rest (ds ++ [{ value := none }]) (ansV (.right (.nat a)) :: out))
  add4Seg : ∀ (a n f : Nat), BH.ofId? f = some (.addP n) → ¬ (Codec.isLibId f = true) →
    ∀ (rest : List SOp) (ds : List DeferredCell) (out : List Val),
    RunF1 {} counterMaskModel envS (bnd k a (⟨4, .fn f⟩ :: rest) ds out)
      (bnd k (a + n) rest (ds ++ [{ value := none }]) (ansV (.right .unit) :: out))
  add6Seg : ∀ (a n f : Nat), BH.ofId? f = some (.addP n) → ¬ (Codec.isLibId f = true) →
    ∀ (rest : List SOp) (ds : List DeferredCell) (out : List Val),
    RunF1 {} counterMaskModel envS (bnd k a (⟨6, .fn f⟩ :: rest) ds out)
      (bnd k (a + n) rest (ds ++ [{ value := none }]) (ansV (.right (.nat a)) :: out))
  add8Seg : ∀ (a n f : Nat), BH.ofId? f = some (.addP n) → ¬ (Codec.isLibId f = true) →
    ∀ (rest : List SOp) (ds : List DeferredCell) (out : List Val),
    RunF1 {} counterMaskModel envS (bnd k a (⟨8, .fn f⟩ :: rest) ds out)
      (bnd k (a + n) rest (ds ++ [{ value := none }]) (ansV (.right (.nat (a + n))) :: out))
  raiseSeg : ∀ (i : Nat), (i == 2 || i == 4 || i == 6 || i == 8) = true →
    ∀ (a f : Nat), BH.ofId? f = some .raiseP → ¬ (Codec.isLibId f = true) →
    ∀ (rest : List SOp) (ds : List DeferredCell) (out : List Val),
    RunF1 {} counterMaskModel envS (bnd k a (⟨i, .fn f⟩ :: rest) ds out)
      (bnd k a rest (ds ++ [{ value := none }]) (ansV (.left (.err bErr)) :: out))
  evErr : ∀ (i : Nat), (i == 3 || i == 5 || i == 7 || i == 9) = true →
    ∀ (a n j f : Nat), BH.ofId? f = some (.effFn j n 2) → ¬ (Codec.isLibId f = true) →
    ∀ (rest : List SOp) (ds : List DeferredCell) (out : List Val),
    RunF1 {} counterMaskModel envS (bnd k a (⟨i, .fn f⟩ :: rest) ds out)
      (bnd k a rest (ds ++ [{ value := none }]) (ansV (.left (.err bErr)) :: markV :: out))
  ev3ok : ∀ (a n j f : Nat), BH.ofId? f = some (.effFn j n 1) → ¬ (Codec.isLibId f = true) →
    ∀ (rest : List SOp) (ds : List DeferredCell) (out : List Val),
    RunF1 {} counterMaskModel envS (bnd k a (⟨3, .fn f⟩ :: rest) ds out)
      (bnd k (a + n) rest (ds ++ [{ value := none }]) (ansV (.right (.nat a)) :: markV :: out))
  ev5ok : ∀ (a n j f : Nat), BH.ofId? f = some (.effFn j n 0) → ¬ (Codec.isLibId f = true) →
    ∀ (rest : List SOp) (ds : List DeferredCell) (out : List Val),
    RunF1 {} counterMaskModel envS (bnd k a (⟨5, .fn f⟩ :: rest) ds out)
      (bnd k (a + n) rest (ds ++ [{ value := none }]) (ansV (.right .unit) :: markV :: out))
  ev7ok : ∀ (a n j f : Nat), BH.ofId? f = some (.effFn j n 0) → ¬ (Codec.isLibId f = true) →
    ∀ (rest : List SOp) (ds : List DeferredCell) (out : List Val),
    RunF1 {} counterMaskModel envS (bnd k a (⟨7, .fn f⟩ :: rest) ds out)
      (bnd k (a + n) rest (ds ++ [{ value := none }]) (ansV (.right (.nat a)) :: markV :: out))
  ev9ok : ∀ (a n j f : Nat), BH.ofId? f = some (.effFn j n 0) → ¬ (Codec.isLibId f = true) →
    ∀ (rest : List SOp) (ds : List DeferredCell) (out : List Val),
    RunF1 {} counterMaskModel envS (bnd k a (⟨9, .fn f⟩ :: rest) ds out)
      (bnd k (a + n) rest (ds ++ [{ value := none }]) (ansV (.right (.nat (a + n))) :: markV :: out))

/-- A behaviour id is not a library id. -/
theorem notLib_of_ofId {f : Nat} {h : BH} (hf : BH.ofId? f = some h) : ¬ (Codec.isLibId f = true) := by
  unfold BH.ofId? at hf
  unfold Codec.isLibId
  split at hf
  · rename_i he
    simp only [beq_iff_eq] at he ⊢
    omega
  · cases hf

set_option maxRecDepth 20000 in
/-- One operation: the segment from the boundary before `o` to the boundary after it. -/
theorem stepSeg {k : Nat} (S : Segs k) (a : Nat) (o : SOp) (tt : List Val) (a' : Nat)
    (h : stepSpec a o = some (tt, a')) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    ∃ ds', RunF1 {} counterMaskModel envS (bnd k a (o :: rest) ds out) (bnd k a' rest ds' (tt.reverse ++ out)) := by
  obtain ⟨i, arg⟩ := o
  unfold stepSpec at h
  simp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, S.getSeg a _ rest ds out⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, S.setSeg a _ rest ds out⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, S.getAndSetSeg a _ rest ds out⟩
  · split at h
    · rename_i n hf
      split at h
      · rename_i hi
        simp only [beq_iff_eq] at hi
        subst hi
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, S.modSeg a n _ hf (notLib_of_ofId hf) rest ds out⟩
      · cases h
    · rename_i n hf
      split at h
      · rename_i hi
        simp only [beq_iff_eq] at hi
        subst hi
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, S.add4Seg a n _ hf (notLib_of_ofId hf) rest ds out⟩
      · split at h
        · rename_i _ hi
          simp only [beq_iff_eq] at hi
          subst hi
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨_, S.add6Seg a n _ hf (notLib_of_ofId hf) rest ds out⟩
        · split at h
          · rename_i _ _ hi
            simp only [beq_iff_eq] at hi
            subst hi
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨_, S.add8Seg a n _ hf (notLib_of_ofId hf) rest ds out⟩
          · cases h
    · rename_i hf
      split at h
      · rename_i hi
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, S.raiseSeg i hi a _ hf (notLib_of_ofId hf) rest ds out⟩
      · cases h
    · rename_i j n md hf
      split at h
      · rename_i hmd
        simp only [beq_iff_eq] at hmd
        subst hmd
        split at h
        · rename_i hi
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨_, S.evErr i hi a n j _ hf (notLib_of_ofId hf) rest ds out⟩
        · cases h
      · split at h
        · rename_i _ hmd
          simp only [beq_iff_eq] at hmd
          subst hmd
          split at h
          · rename_i hi
            simp only [beq_iff_eq] at hi
            subst hi
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨_, S.ev3ok a n j _ hf (notLib_of_ofId hf) rest ds out⟩
          · cases h
        · split at h
          · rename_i _ _ hmd
            simp only [beq_iff_eq] at hmd
            subst hmd
            split at h
            · rename_i hi
              simp only [beq_iff_eq] at hi
              subst hi
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨_, S.ev5ok a n j _ hf (notLib_of_ofId hf) rest ds out⟩
            · split at h
              · rename_i _ hi
                simp only [beq_iff_eq] at hi
                subst hi
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                exact ⟨_, S.ev7ok a n j _ hf (notLib_of_ofId hf) rest ds out⟩
              · split at h
                · rename_i _ _ hi
                  simp only [beq_iff_eq] at hi
                  subst hi
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  exact ⟨_, S.ev9ok a n j _ hf (notLib_of_ofId hf) rest ds out⟩
                · cases h
          · cases h
    · cases h
  · cases h

/-- The property of an observation (the conclusion of `acSeqSpec`). -/
def Q (t : List Val) (fin : Nat) (o : Obs) : Prop :=
  o.summary = .done (.succeeded (.nat fin)) ∧ o.out.reverse = t

/-- The boundary families: the trace so far, followed by the `seqSpec` trace of the rest, is `t`. -/
def B (k : Nat) (t : List Val) (fin : Nat) (S : Fam CounterMask) : Prop :=
  ∃ a rest ds out t', S = bnd k a rest ds out ∧ seqSpec a rest = some (t', fin) ∧ out.reverse ++ t' = t

theorem hB {k : Nat} (Sg : Segs k) (t : List Val) (fin : Nat) :
    ∀ S, B k t fin S → Term (M := CounterMask) (Q t fin) S ∨
      ∃ T, RunF1 {} counterMaskModel envS S T ∧ (B k t fin T ∨ Term (Q t fin) T) := by
  rintro S ⟨a, rest, ds, out, t', rfl, hs, ht⟩
  match rest, hs with
  | [], hs =>
    simp only [seqSpec, Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨T, hr, he⟩ := Sg.endSeg a ds out
    refine Or.inr ⟨T, hr, Or.inr fun rt g => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := he rt g
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [h5]
    refine ⟨rfl, ?_⟩
    simp only [obsOf, h6]
    simpa using ht
  | o :: rest', hs =>
    simp only [seqSpec] at hs
    split at hs
    · rename_i tt a' hst
      split at hs
      · rename_i t'' fin' hrest
        simp only [Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        obtain ⟨ds', hr⟩ := stepSeg Sg a o tt a' hst rest' ds out
        refine Or.inr ⟨_, hr, Or.inl ⟨a', rest', ds', tt.reverse ++ out, t'', rfl, hrest, ?_⟩⟩
        rw [← ht]
        simp
      · cases hs
    · cases hs

/-- `acSeqSpec` from the segments of both implementations. -/
theorem acSeqSpec_of_segs (S0 : Segs 0) (S1 : Segs 1) : acSeqSpec := by
  intro k fac init ops t fin hk hfac hspec fuel cs h hh
  have Sk : Segs k := by
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · exact S0
    · exact S1
  have hinit : Good {} counterMaskModel envS (B k t fin) (Q t fin)
      (initFam counterMaskModel (seqProg k fac (.nat init) ops 0)) := by
    have hr : RunF1 {} counterMaskModel envS (initFam counterMaskModel (seqProg k fac (.nat init) ops 0))
        (bnd k init ops [] []) := by
      rcases (by omega : fac = 0 ∨ fac = 1) with rfl | rfl
      · exact Sk.initOf init ops
      · exact Sk.initEmpty init ops
    exact ⟨_, hr.runF, Or.inl ⟨init, ops, [], [], t, rfl, hspec, by simp⟩⟩
  have hq := halts_of_good (B := B k t fin) (Q := Q t fin) (hB Sk t fin) hinit fuel cs hh
  exact ⟨hq.1, hq.2⟩

end CatsEffectInLean.Proofs.Phase8.ACSeq
