import CatsEffectInLean.Proofs.Phase7.DequeueFrontN

/-!
# CE-0120 fixed-twin check (decision 39; `TwinChecks`)

The fixed twin (variant `vFixed = 50` of `Std/Dequeue.lean`: the recursion of `_tryOfferN` is
`_tryOfferN(t)(_tryOffer)`, so every element goes through `tryOfferFront`) meets the conclusion of
`dqAtFront` on a small family of inputs, for the default schedule (`pick 0`) and the schedules
with one preemption at step 10, 20, ..., 60; v3.7.1 (variant 0) does not (`dqAtFront_refuted`,
and `old_frontN_fails` below). The family: `bounded(3)`, `bounded(4)` and `unbounded`; `xs` of
length 0-2 and `l` of length 2-3 with room for all. Supporting evidence for the bug record, not a
registered property.
-/

namespace CatsEffectInLean.Proofs.Phase7

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Props.Phase7.Dequeue

/-- The claim of `dqAtFront` on one observation (stopped runs only). -/
def frontNClaim (xs l : List Val) (o : Option Obs) : Bool :=
  match o with
  | some o =>
    o.summary == .done (.succeeded .unit) &&
      decide ((evOfferedN, 0, Val.pair (listV l) (listV [])) ∈ events o.out) &&
      ((drainedOf o.out).take l.length).isPerm l && (drainedOf o.out).drop l.length == xs
  | none => true

/-- The schedule with one preemption at step `p` (`p = 0`: none). -/
def frontNPreempt (p : Nat) : List PChoice :=
  if p == 0 then [] else (List.replicate (p - 1) (.pick 0)) ++ [.preempt]

/-- The claim for variant `v` on target `t`, inputs `xs`, `l`, all preemption points. -/
def frontNCheck (v : Nat) (t : Tgt) (xs l : List Val) : Bool :=
  [0, 10, 20, 30, 40, 50, 60].all fun p =>
    frontNClaim xs l (runObsP {} counterMaskModel (henv CatsEffectInLean.Std.PQueue.natLe) 3000
      (frontNPreempt p) (rootIO t v [atFrontScript xs l] [] (.join [0])))

def dqn (k : Nat) : Val := .nat k

theorem fixed_frontN_0 : frontNCheck CatsEffectInLean.Std.Dequeue.vFixed .dqU [dqn 1] [dqn 2, dqn 3] = true := by
  decide +kernel
theorem fixed_frontN_1 : frontNCheck CatsEffectInLean.Std.Dequeue.vFixed .dqU [] [dqn 2, dqn 3, dqn 4] = true := by
  decide +kernel
theorem fixed_frontN_2 : frontNCheck CatsEffectInLean.Std.Dequeue.vFixed (.dq 3) [dqn 1] [dqn 2, dqn 3] = true := by
  decide +kernel
theorem fixed_frontN_3 : frontNCheck CatsEffectInLean.Std.Dequeue.vFixed (.dq 4) [dqn 1, dqn 5] [dqn 2, dqn 3] = true := by
  decide +kernel
theorem fixed_frontN_4 : frontNCheck CatsEffectInLean.Std.Dequeue.vFixed .dqU [dqn 1, dqn 5] [dqn 2, dqn 3, dqn 4] = true := by
  decide +kernel

/-- v3.7.1 fails the same check. -/
theorem old_frontN_fails : frontNCheck 0 (.dq 3) [dqn 1] [dqn 2, dqn 3] = false := by
  decide +kernel

/-- All checks of this module (the result theorem of `scripts/check_twin_checks.sh`). -/
theorem DequeueFrontNFixed.all_checks :
    frontNCheck CatsEffectInLean.Std.Dequeue.vFixed .dqU [dqn 1] [dqn 2, dqn 3] = true ∧
    frontNCheck CatsEffectInLean.Std.Dequeue.vFixed .dqU [] [dqn 2, dqn 3, dqn 4] = true ∧
    frontNCheck CatsEffectInLean.Std.Dequeue.vFixed (.dq 3) [dqn 1] [dqn 2, dqn 3] = true ∧
    frontNCheck CatsEffectInLean.Std.Dequeue.vFixed (.dq 4) [dqn 1, dqn 5] [dqn 2, dqn 3] = true ∧
    frontNCheck CatsEffectInLean.Std.Dequeue.vFixed .dqU [dqn 1, dqn 5] [dqn 2, dqn 3, dqn 4] = true ∧
    frontNCheck 0 (.dq 3) [dqn 1] [dqn 2, dqn 3] = false :=
  ⟨fixed_frontN_0, fixed_frontN_1, fixed_frontN_2, fixed_frontN_3, fixed_frontN_4, old_frontN_fails⟩

end CatsEffectInLean.Proofs.Phase7
