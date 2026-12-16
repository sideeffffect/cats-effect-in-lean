import CatsEffectInLean.Props.Phase7.Queue

/-!
# Spec bookkeeping for the Queue `seqSpec` harness (track Q5, batch 8.10)

The coupling invariant of the Queue harness (raw note `2026-12-15-phase8-track-q4-notes.md`,
gap item 2) ties the trace that the child has written to the specification `specRun`: at a
script boundary with contents `q` and the rest `rest` of the script `s₀`,

`evs out ++ (specRun r q rest).1 = (specRun r [] s₀).1` and the blocked flags agree
(`BK`). This module proves how `BK` moves: one op that does not block (`bk_step`), an op that
blocks (`bk_block`), the end of the script with the root's `joined` event and the drain
(`bk_end`). Light module: list facts only.

Track Q9 (batch 8.14): the bookkeeping uses `evs`, a strict reading of the trace, not
`events`. `evs` decodes every value (a value that is not an event value gets tag `8`, which no
spec event has), so `evs out = (specRun r [] s₀).1` fixes `out` itself (`evs_inj`), and it
gives `events out = (specRun r [] s₀).1` (`events_of_evs`). `std.Queue.twinSeq.ordinary` needs
the equality of the traces, not only of their events.
-/

namespace CatsEffectInLean.Proofs.Phase8.QueueSpecSteps

open CatsEffectInLean.Model CatsEffectInLean.Props.Phase7.Queue

set_option autoImplicit false

/-- One event value appended to the trace (newest first) adds one decoded event at the end. -/
theorem events_cons_ev (t i : Nat) (x : Val) (out : List Val) :
    events (ev t i x :: out) = events out ++ [(t, i, x)] := by
  simp [events, ev, List.filterMap_append]

/-- Decode one trace value. A value that is not an event value gets tag `8`: no spec event has
it (`specRun_tag_lt`). -/
def decEv : Val → Nat × Nat × Val
  | .pair (.nat t) (.pair (.nat i) x) => (t, i, x)
  | v => (8, 0, v)

/-- The strict reading of a trace: every value, in emission order. -/
def evs (out : List Val) : List (Nat × Nat × Val) := out.reverse.map decEv

theorem evs_nil : evs [] = [] := rfl

theorem evs_cons_ev (t i : Nat) (x : Val) (out : List Val) :
    evs (ev t i x :: out) = evs out ++ [(t, i, x)] := by
  simp [evs, ev, decEv]

/-- A decoded value with a tag other than `8` is the event value of its decoding. -/
theorem decEv_eq {v : Val} (h : (decEv v).1 ≠ 8) : v = ev (decEv v).1 (decEv v).2.1 (decEv v).2.2 := by
  unfold decEv at h ⊢
  split
  · rfl
  · simp at h

theorem decEv_inj {v w : Val} (h : decEv v = decEv w) (h8 : (decEv v).1 ≠ 8) : v = w := by
  have hw : (decEv w).1 ≠ 8 := by rw [← h]; exact h8
  rw [decEv_eq h8, decEv_eq hw, h]

theorem map_decEv_inj : ∀ {a b : List Val}, a.map decEv = b.map decEv →
    (∀ e ∈ a.map decEv, e.1 ≠ 8) → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | v :: a, w :: b, h, h8 => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hv : (decEv v).1 ≠ 8 := h8 _ (by simp)
    rw [decEv_inj h.1 hv, map_decEv_inj h.2 (fun e he => h8 e (by simp [he]))]

/-- Two traces with the same strict reading, and no tag `8` in it, are equal. -/
theorem evs_inj {a b : List Val} (h : evs a = evs b) (h8 : ∀ e ∈ evs a, e.1 ≠ 8) : a = b := by
  have := map_decEv_inj h h8
  simpa using this

theorem filterMap_of_decEv : ∀ (l : List Val), (∀ e ∈ l.map decEv, e.1 ≠ 8) →
    l.filterMap (fun
      | .pair (.nat t) (.pair (.nat i) x) => some (t, i, x)
      | _ => none) = l.map decEv
  | [], _ => rfl
  | v :: l, h8 => by
    have hv : (decEv v).1 ≠ 8 := h8 _ (by simp)
    have ih := filterMap_of_decEv l (fun e he => h8 e (by simp [he]))
    rw [decEv_eq hv]
    simp only [List.filterMap_cons, List.map_cons, ih]
    simp [ev, decEv]

/-- With no tag `8`, the strict reading is the reading of the statements (`events`). -/
theorem events_of_evs {out : List Val} {es : List (Nat × Nat × Val)} (h : evs out = es)
    (h8 : ∀ e ∈ es, e.1 ≠ 8) : events out = es := by
  rw [← h] at h8 ⊢
  exact filterMap_of_decEv out.reverse h8

theorem specRun_cons_some (r : Rule) (q : List Val) (op : Op) (rest : List Op)
    (es : List (Nat × Nat × Val)) (q' : List Val) (h : specOp r q op = some (es, q')) :
    specRun r q (op :: rest) = (es ++ (specRun r q' rest).1, (specRun r q' rest).2) := by
  simp [specRun, h]

/-- The events that an op that blocks records before it blocks (`offer`: its start). -/
def blockEvs : Op → List (Nat × Nat × Val)
  | .offer x => [(6, 0, x)]
  | _ => []

theorem specRun_cons_none (r : Rule) (q : List Val) (op : Op) (rest : List Op)
    (h : specOp r q op = none) :
    specRun r q (op :: rest) = (blockEvs op, true) := by
  cases op <;> simp only [specRun, h, blockEvs]

/-- The bookkeeping at a script boundary: the trace so far, then the spec of the rest from the
contents `q`, is the spec of the whole script `s₀`; the blocked flags agree. -/
def BK (r : Rule) (s₀ : List Op) (out : List Val) (q : List Val) (rest : List Op) : Prop :=
  evs out ++ (specRun r q rest).1 = (specRun r [] s₀).1 ∧ (specRun r q rest).2 = (specRun r [] s₀).2

theorem bk_init (r : Rule) (s₀ : List Op) : BK r s₀ [] [] s₀ := by
  simp [BK, evs]

/-- An op that does not block: its events are appended and the contents change as the spec says. -/
theorem bk_step {r : Rule} {s₀ : List Op} {out out' : List Val} {q q' : List Val} {op : Op}
    {rest : List Op} {es : List (Nat × Nat × Val)} (hb : BK r s₀ out q (op :: rest))
    (hs : specOp r q op = some (es, q')) (he : evs out' = evs out ++ es) :
    BK r s₀ out' q' rest := by
  obtain ⟨h1, h2⟩ := hb
  rw [specRun_cons_some r q op rest es q' hs] at h1 h2
  refine ⟨?_, h2⟩
  rw [he, List.append_assoc]
  exact h1

/-- An op that blocks: the trace with the op's start events is the whole spec, and the spec
blocks. -/
theorem bk_block {r : Rule} {s₀ : List Op} {out out' : List Val} {q : List Val} {op : Op}
    {rest : List Op} (hb : BK r s₀ out q (op :: rest)) (hs : specOp r q op = none)
    (he : evs out' = evs out ++ blockEvs op) :
    evs out' = (specRun r [] s₀).1 ∧ (specRun r [] s₀).2 = true := by
  obtain ⟨h1, h2⟩ := hb
  rw [specRun_cons_none r q op rest hs] at h1 h2
  exact ⟨he.trans h1, h2.symm⟩

/-- The drained events of contents `q`, newest first (as `QueueSegs.drainedOut`). -/
def drainedOut (q : List Val) : List Val := (q.map (ev evDrained 0)).reverse

theorem evs_drainedOut (q : List Val) (out : List Val) :
    evs (drainedOut q ++ out) = evs out ++ q.map fun a => (4, 0, a) := by
  induction q generalizing out with
  | nil => simp [drainedOut]
  | cons a q ih =>
    have e : drainedOut (a :: q) ++ out = drainedOut q ++ (ev evDrained 0 a :: out) := by
      simp [drainedOut]
    rw [e, ih, evs_cons_ev]
    simp [evDrained]

/-- The end of the script: the child's trace, then the root's `joined` event and the drain of
the contents, is the whole spec, and the spec does not block. -/
theorem bk_end {r : Rule} {s₀ : List Op} {out : List Val} {q : List Val} (hb : BK r s₀ out q []) :
    evs (drainedOut q ++ ev evJoined 0 (Val.ocSucceeded .unit) :: out) = (specRun r [] s₀).1 ∧
      (specRun r [] s₀).2 = false := by
  obtain ⟨h1, h2⟩ := hb
  simp only [specRun] at h1 h2
  refine ⟨?_, h2.symm⟩
  rw [evs_drainedOut, evs_cons_ev, ← h1]
  simp [evJoined]

/-- The bookkeeping at the end of a script with contents `q`, for any final spec `Sp` (the
one-child core, `QueueConcCore`, is generic in the spec): the trace, then `joined` and the drain
of `q`, is `Sp`, and `Sp` does not block. For the Queue spec it is `BK r s₀ out q []`
(`bk_nil_iff`). -/
def BKe (Sp : List (Nat × Nat × Val) × Bool) (out : List Val) (q : List Val) : Prop :=
  evs out ++ ((7, 0, .ocSucceeded .unit) :: q.map fun a => (4, 0, a)) = Sp.1 ∧ false = Sp.2

theorem bk_nil_iff (r : Rule) (s₀ : List Op) (out q : List Val) :
    BK r s₀ out q [] ↔ BKe (specRun r [] s₀) out q := Iff.rfl

theorem bke_end {Sp : List (Nat × Nat × Val) × Bool} {out : List Val} {q : List Val} (hb : BKe Sp out q) :
    evs (drainedOut q ++ ev evJoined 0 (Val.ocSucceeded .unit) :: out) = Sp.1 ∧ Sp.2 = false := by
  obtain ⟨h1, h2⟩ := hb
  refine ⟨?_, h2.symm⟩
  rw [evs_drainedOut, evs_cons_ev, ← h1]
  simp [evJoined]

/-- Every event of one spec op has a tag below `8`. -/
theorem specOp_tag_lt {r : Rule} {q : List Val} {op : Op} {es : List (Nat × Nat × Val)} {q' : List Val}
    (h : specOp r q op = some (es, q')) : ∀ e ∈ es, e.1 < 8 := by
  cases op <;> cases r <;> cases q <;> simp only [specOp] at h <;> (repeat' split at h) <;>
    simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨h1, -⟩ := h <;>
    subst h1 <;> simp

/-- Every event of the spec has a tag below `8` (so `evs` and `events` agree on it). -/
theorem specRun_tag_lt (r : Rule) : ∀ (s : List Op) (q : List Val), ∀ e ∈ (specRun r q s).1, e.1 < 8
  | [], q => by simp [specRun]
  | op :: rest, q => by
    cases h : specOp r q op with
    | none =>
      rw [specRun_cons_none r q op rest h]
      cases op <;> simp [blockEvs]
    | some p =>
      obtain ⟨es, q'⟩ := p
      rw [specRun_cons_some r q op rest es q' h]
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact specOp_tag_lt h e he
      · exact specRun_tag_lt r rest q' e he

/-- With at most `c - q.length` ops that add an element (`offer`, `tryOffer`), the rule
`block c` and the rule `unbounded` give the same spec: no add op meets a full buffer. -/
theorem specRun_block_eq_unbounded (c : Nat) :
    ∀ (s : List Op) (q : List Val), q.length + s.countP Op.adds ≤ c →
      specRun (.block c) q s = specRun .unbounded q s
  | [], _, _ => rfl
  | op :: rest, q, h => by
    rw [List.countP_cons] at h
    cases op with
    | offer x =>
      have hc : q.length < c := by simp [Op.adds] at h; omega
      have e1 : specOp (.block c) q (.offer x) = some ([(6, 0, x), (0, 0, x)], q ++ [x]) := by
        simp [specOp, hc]
      have e2 : specOp .unbounded q (.offer x) = some ([(6, 0, x), (0, 0, x)], q ++ [x]) := rfl
      rw [specRun_cons_some _ _ _ _ _ _ e1, specRun_cons_some _ _ _ _ _ _ e2,
        specRun_block_eq_unbounded c rest (q ++ [x]) (by simp [Op.adds] at h ⊢; omega)]
    | tryOffer x =>
      have hc : q.length < c := by simp [Op.adds] at h; omega
      have e1 : specOp (.block c) q (.tryOffer x) = some ([(3, 0, .pair x (.bool true))], q ++ [x]) := by
        simp [specOp, hc]
      have e2 : specOp .unbounded q (.tryOffer x) = some ([(3, 0, .pair x (.bool true))], q ++ [x]) := rfl
      rw [specRun_cons_some _ _ _ _ _ _ e1, specRun_cons_some _ _ _ _ _ _ e2,
        specRun_block_eq_unbounded c rest (q ++ [x]) (by simp [Op.adds] at h ⊢; omega)]
    | take =>
      cases q with
      | nil => rfl
      | cons a q =>
        have e1 : specOp (.block c) (a :: q) .take = some ([(1, 0, a)], q) := rfl
        have e2 : specOp .unbounded (a :: q) .take = some ([(1, 0, a)], q) := rfl
        rw [specRun_cons_some _ _ _ _ _ _ e1, specRun_cons_some _ _ _ _ _ _ e2,
          specRun_block_eq_unbounded c rest q (by simp [Op.adds] at h ⊢; omega)]
    | tryTake =>
      cases q with
      | nil =>
        have e1 : specOp (.block c) [] .tryTake = some ([(2, 0, .none)], []) := rfl
        have e2 : specOp .unbounded [] .tryTake = some ([(2, 0, .none)], []) := rfl
        rw [specRun_cons_some _ _ _ _ _ _ e1, specRun_cons_some _ _ _ _ _ _ e2,
          specRun_block_eq_unbounded c rest [] (by simp [Op.adds] at h ⊢; omega)]
      | cons a q =>
        have e1 : specOp (.block c) (a :: q) .tryTake = some ([(2, 0, .some a)], q) := rfl
        have e2 : specOp .unbounded (a :: q) .tryTake = some ([(2, 0, .some a)], q) := rfl
        rw [specRun_cons_some _ _ _ _ _ _ e1, specRun_cons_some _ _ _ _ _ _ e2,
          specRun_block_eq_unbounded c rest q (by simp [Op.adds] at h ⊢; omega)]
    | size =>
      have e1 : specOp (.block c) q .size = some ([(5, 0, .nat q.length)], q) := rfl
      have e2 : specOp .unbounded q .size = some ([(5, 0, .nat q.length)], q) := rfl
      rw [specRun_cons_some _ _ _ _ _ _ e1, specRun_cons_some _ _ _ _ _ _ e2,
        specRun_block_eq_unbounded c rest q (by simp [Op.adds] at h ⊢; omega)]
    | cede =>
      have e1 : specOp (.block c) q .cede = some ([], q) := rfl
      have e2 : specOp .unbounded q .cede = some ([], q) := rfl
      rw [specRun_cons_some _ _ _ _ _ _ e1, specRun_cons_some _ _ _ _ _ _ e2,
        specRun_block_eq_unbounded c rest q (by simp [Op.adds] at h ⊢; omega)]

/-- The summary part of the statement from the blocked flag. -/
theorem summary_of_flag (s : List Op) (r : Rule) (b : Bool) (hb : (specRun r [] s).2 = b) :
    (if (specRun r [] s).2 then Summary.blocked else .done (.succeeded .unit)) =
      (if b then Summary.blocked else .done (.succeeded .unit)) := by
  rw [hb]

end CatsEffectInLean.Proofs.Phase8.QueueSpecSteps
