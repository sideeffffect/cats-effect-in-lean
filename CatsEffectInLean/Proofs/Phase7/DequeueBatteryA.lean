import CatsEffectInLean.Proofs.Phase7.DequeueDefs

/-!
# `Dequeue` decision 63 battery, part A (Phase 7, track D)

Each theorem: the mirror variant (`Std/Dequeue.lean`, `vcode i w`: operation `i` (`DOp.idx`), wrong kind
`w` = raises, hangs, drops, doubles) breaks `dqSeqSpec` on `dqAllScript` (`bounded(10)`; the
`unbounded` factory: `Dequeue.unbounded`). `size` drops/doubles are meaningless (a read: the drop
answers the real size, a second read is not observable); the factories have no drop/double.
Kernel runs (`decide +kernel`, fuel 3000, default schedule; about 17 s and 3 GB each): in lean_lib
`HeavyProofs` (decision 69; not the default build). The table is in `wiki/cats-effect/dequeue-pqueue-model.md`.
-/

namespace CatsEffectInLean.Proofs.Phase7.DequeueBatteryA

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.Dequeue
open CatsEffectInLean.Proofs.Phase7.Dequeue
open CatsEffectInLean.Std.Dequeue (vcode)

set_option maxRecDepth 100000 in
/-- Variant `vcode 0 0`. -/
theorem offerBack_raises : ¬ DqSeqSpecV (vcode 0 0) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 0 1`. -/
theorem offerBack_hangs : ¬ DqSeqSpecV (vcode 0 1) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 0 2`. -/
theorem offerBack_drops : ¬ DqSeqSpecV (vcode 0 2) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 0 3`. -/
theorem offerBack_doubles : ¬ DqSeqSpecV (vcode 0 3) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 1 0`. -/
theorem offerFront_raises : ¬ DqSeqSpecV (vcode 1 0) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 1 1`. -/
theorem offerFront_hangs : ¬ DqSeqSpecV (vcode 1 1) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 1 2`. -/
theorem offerFront_drops : ¬ DqSeqSpecV (vcode 1 2) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 1 3`. -/
theorem offerFront_doubles : ¬ DqSeqSpecV (vcode 1 3) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 2 0`. -/
theorem tryOfferBack_raises : ¬ DqSeqSpecV (vcode 2 0) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 2 1`. -/
theorem tryOfferBack_hangs : ¬ DqSeqSpecV (vcode 2 1) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 2 2`. -/
theorem tryOfferBack_drops : ¬ DqSeqSpecV (vcode 2 2) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 2 3`. -/
theorem tryOfferBack_doubles : ¬ DqSeqSpecV (vcode 2 3) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 3 0`. -/
theorem tryOfferFront_raises : ¬ DqSeqSpecV (vcode 3 0) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 3 1`. -/
theorem tryOfferFront_hangs : ¬ DqSeqSpecV (vcode 3 1) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 3 2`. -/
theorem tryOfferFront_drops : ¬ DqSeqSpecV (vcode 3 2) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 3 3`. -/
theorem tryOfferFront_doubles : ¬ DqSeqSpecV (vcode 3 3) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 4 0`. -/
theorem takeBack_raises : ¬ DqSeqSpecV (vcode 4 0) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 4 1`. -/
theorem takeBack_hangs : ¬ DqSeqSpecV (vcode 4 1) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 4 2`. -/
theorem takeBack_drops : ¬ DqSeqSpecV (vcode 4 2) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 4 3`. -/
theorem takeBack_doubles : ¬ DqSeqSpecV (vcode 4 3) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 5 0`. -/
theorem takeFront_raises : ¬ DqSeqSpecV (vcode 5 0) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 5 1`. -/
theorem takeFront_hangs : ¬ DqSeqSpecV (vcode 5 1) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 5 2`. -/
theorem takeFront_drops : ¬ DqSeqSpecV (vcode 5 2) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 5 3`. -/
theorem takeFront_doubles : ¬ DqSeqSpecV (vcode 5 3) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 6 0`. -/
theorem tryTakeBack_raises : ¬ DqSeqSpecV (vcode 6 0) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 6 1`. -/
theorem tryTakeBack_hangs : ¬ DqSeqSpecV (vcode 6 1) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 6 2`. -/
theorem tryTakeBack_drops : ¬ DqSeqSpecV (vcode 6 2) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 6 3`. -/
theorem tryTakeBack_doubles : ¬ DqSeqSpecV (vcode 6 3) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

/-- All rows of this module (one conjunct per row). -/
theorem all_checks :
    ¬ DqSeqSpecV (vcode 0 0) ∧
    ¬ DqSeqSpecV (vcode 0 1) ∧
    ¬ DqSeqSpecV (vcode 0 2) ∧
    ¬ DqSeqSpecV (vcode 0 3) ∧
    ¬ DqSeqSpecV (vcode 1 0) ∧
    ¬ DqSeqSpecV (vcode 1 1) ∧
    ¬ DqSeqSpecV (vcode 1 2) ∧
    ¬ DqSeqSpecV (vcode 1 3) ∧
    ¬ DqSeqSpecV (vcode 2 0) ∧
    ¬ DqSeqSpecV (vcode 2 1) ∧
    ¬ DqSeqSpecV (vcode 2 2) ∧
    ¬ DqSeqSpecV (vcode 2 3) ∧
    ¬ DqSeqSpecV (vcode 3 0) ∧
    ¬ DqSeqSpecV (vcode 3 1) ∧
    ¬ DqSeqSpecV (vcode 3 2) ∧
    ¬ DqSeqSpecV (vcode 3 3) ∧
    ¬ DqSeqSpecV (vcode 4 0) ∧
    ¬ DqSeqSpecV (vcode 4 1) ∧
    ¬ DqSeqSpecV (vcode 4 2) ∧
    ¬ DqSeqSpecV (vcode 4 3) ∧
    ¬ DqSeqSpecV (vcode 5 0) ∧
    ¬ DqSeqSpecV (vcode 5 1) ∧
    ¬ DqSeqSpecV (vcode 5 2) ∧
    ¬ DqSeqSpecV (vcode 5 3) ∧
    ¬ DqSeqSpecV (vcode 6 0) ∧
    ¬ DqSeqSpecV (vcode 6 1) ∧
    ¬ DqSeqSpecV (vcode 6 2) ∧
    ¬ DqSeqSpecV (vcode 6 3) :=
  ⟨offerBack_raises, offerBack_hangs, offerBack_drops, offerBack_doubles, offerFront_raises, offerFront_hangs, offerFront_drops, offerFront_doubles, tryOfferBack_raises, tryOfferBack_hangs, tryOfferBack_drops, tryOfferBack_doubles, tryOfferFront_raises, tryOfferFront_hangs, tryOfferFront_drops, tryOfferFront_doubles, takeBack_raises, takeBack_hangs, takeBack_drops, takeBack_doubles, takeFront_raises, takeFront_hangs, takeFront_drops, takeFront_doubles, tryTakeBack_raises, tryTakeBack_hangs, tryTakeBack_drops, tryTakeBack_doubles⟩

end CatsEffectInLean.Proofs.Phase7.DequeueBatteryA
