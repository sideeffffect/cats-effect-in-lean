import CatsEffectInLean.Props.Phase7.Dequeue

/-!
# `tryOfferFrontN` puts the list at the front: refuted (CE-0120)

`Props.Phase7.Dequeue.dqAtFront` is false. Witness: `Dequeue.unbounded`, one fiber that runs
`offerBack(1)`, then `tryOfferFrontN(List(2, 3))`; the root joins it and drains the dequeue from
the front.

`_tryOfferN` (`Dequeue.scala:492-500`) offers the head `2` with `tryOfferFront`, then recurses
with `tryOfferN(t)`. That is `QueueSink.tryOfferN(t, tryOffer)` (`Queue.scala`, `QueueSink`), and
`tryOffer` of a dequeue is `tryOfferBack` (`Dequeue.scala:490`). So `3` goes to the back: the drain
is `2, 1, 3`, not `[2, 3]` (in any order) then `1`. The run is the default schedule (`pick 0` at
each step), fuel 3000; the kernel evaluates it.
-/

namespace CatsEffectInLean.Proofs.Phase7

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Props.Phase7.Dequeue

/-- The witness root. -/
def frontNRoot : IO :=
  rootIO .dqU 0 [atFrontScript [.nat 1] [.nat 2, .nat 3]] [] (.join [0])

/-- The witness run: `Succeeded`, `tryOfferFrontN` returned `[]`, the drain is `2, 1, 3`. -/
theorem frontNRun :
    (runObsP {} counterMaskModel (henv CatsEffectInLean.Std.PQueue.natLe) 3000 [] frontNRoot).map
        (fun o => (o.summary, decide ((evOfferedN, 0, Val.pair (listV [.nat 2, .nat 3]) (listV [])) ∈ events o.out),
          drainedOf o.out)) =
      some (.done (.succeeded .unit), true, [.nat 2, .nat 1, .nat 3]) := by
  decide +kernel

theorem dqAtFront_refuted : ¬ dqAtFront := by
  intro h
  cases hr : runObsP {} counterMaskModel (henv CatsEffectInLean.Std.PQueue.natLe) 3000 [] frontNRoot with
  | none => have := frontNRun; rw [hr] at this; cases this
  | some o =>
    have hd : drainedOf o.out = [.nat 2, .nat 1, .nat 3] := by
      have := frontNRun; rw [hr] at this; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
      exact this.2.2
    have hcap : [Val.nat 1].length + [Val.nat 2, .nat 3].length ≤ capOf .dqU := by decide
    obtain ⟨_, _, _, hx⟩ := h .dqU [.nat 1] [.nat 2, .nat 3] (.inr rfl) hcap o ⟨3000, [], hr⟩
    rw [hd] at hx
    simp at hx

end CatsEffectInLean.Proofs.Phase7
