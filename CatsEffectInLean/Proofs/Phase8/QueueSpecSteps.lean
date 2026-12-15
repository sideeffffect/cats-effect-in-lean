import CatsEffectInLean.Props.Phase7.Queue

/-!
# Spec bookkeeping for the Queue `seqSpec` harness (track Q5, batch 8.10)

The coupling invariant of the Queue harness (raw note `2026-12-15-phase8-track-q4-notes.md`,
gap item 2) ties the trace that the child has written to the specification `specRun`: at a
script boundary with contents `q` and the rest `rest` of the script `s₀`,

`events out ++ (specRun r q rest).1 = (specRun r [] s₀).1` and the blocked flags agree
(`BK`). This module proves how `BK` moves: one op that does not block (`bk_step`), an op that
blocks (`bk_block`), the end of the script with the root's `joined` event and the drain
(`bk_end`). Light module: list facts only.
-/

namespace CatsEffectInLean.Proofs.Phase8.QueueSpecSteps

open CatsEffectInLean.Model CatsEffectInLean.Props.Phase7.Queue

set_option autoImplicit false

/-- One event value appended to the trace (newest first) adds one decoded event at the end. -/
theorem events_cons_ev (t i : Nat) (x : Val) (out : List Val) :
    events (ev t i x :: out) = events out ++ [(t, i, x)] := by
  simp [events, ev, List.filterMap_append]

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
  events out ++ (specRun r q rest).1 = (specRun r [] s₀).1 ∧ (specRun r q rest).2 = (specRun r [] s₀).2

theorem bk_init (r : Rule) (s₀ : List Op) : BK r s₀ [] [] s₀ := by
  simp [BK, events]

/-- An op that does not block: its events are appended and the contents change as the spec says. -/
theorem bk_step {r : Rule} {s₀ : List Op} {out out' : List Val} {q q' : List Val} {op : Op}
    {rest : List Op} {es : List (Nat × Nat × Val)} (hb : BK r s₀ out q (op :: rest))
    (hs : specOp r q op = some (es, q')) (he : events out' = events out ++ es) :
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
    (he : events out' = events out ++ blockEvs op) :
    events out' = (specRun r [] s₀).1 ∧ (specRun r [] s₀).2 = true := by
  obtain ⟨h1, h2⟩ := hb
  rw [specRun_cons_none r q op rest hs] at h1 h2
  exact ⟨he.trans h1, h2.symm⟩

/-- The drained events of contents `q`, newest first (as `QueueSegs.drainedOut`). -/
def drainedOut (q : List Val) : List Val := (q.map (ev evDrained 0)).reverse

theorem events_drainedOut (q : List Val) (out : List Val) :
    events (drainedOut q ++ out) = events out ++ q.map fun a => (4, 0, a) := by
  induction q generalizing out with
  | nil => simp [drainedOut]
  | cons a q ih =>
    have e : drainedOut (a :: q) ++ out = drainedOut q ++ (ev evDrained 0 a :: out) := by
      simp [drainedOut]
    rw [e, ih, events_cons_ev]
    simp [evDrained]

/-- The end of the script: the child's trace, then the root's `joined` event and the drain of
the contents, is the whole spec, and the spec does not block. -/
theorem bk_end {r : Rule} {s₀ : List Op} {out : List Val} {q : List Val} (hb : BK r s₀ out q []) :
    events (drainedOut q ++ ev evJoined 0 (Val.ocSucceeded .unit) :: out) = (specRun r [] s₀).1 ∧
      (specRun r [] s₀).2 = false := by
  obtain ⟨h1, h2⟩ := hb
  simp only [specRun] at h1 h2
  refine ⟨?_, h2.symm⟩
  rw [events_drainedOut, events_cons_ev, ← h1]
  simp [evJoined]

/-- The summary part of the statement from the blocked flag. -/
theorem summary_of_flag (s : List Op) (r : Rule) (b : Bool) (hb : (specRun r [] s).2 = b) :
    (if (specRun r [] s).2 then Summary.blocked else .done (.succeeded .unit)) =
      (if b then Summary.blocked else .done (.succeeded .unit)) := by
  rw [hb]

end CatsEffectInLean.Proofs.Phase8.QueueSpecSteps
