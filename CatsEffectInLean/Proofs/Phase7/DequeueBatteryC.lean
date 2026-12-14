import CatsEffectInLean.Proofs.Phase7.DequeueDefs

/-!
# `PQueue` decision 63 battery, part C (Phase 7, track D)

Each theorem: the mirror variant (`Std/PQueue.lean`, `vcode i w`: operation `i` (`POp.idx`)) breaks
`pqSeqSpec` on `pqAllScript` (`bounded(10)`; `unbounded` for its factory; order `natLe`). `size`
drops/doubles are meaningless; the factories have no drop/double.
Kernel runs (`decide +kernel`, fuel 3000, default schedule; about 17 s and 3 GB each): in lean_lib
`HeavyProofs` (decision 69; not the default build). The table is in `wiki/cats-effect/dequeue-pqueue-model.md`.
-/

namespace CatsEffectInLean.Proofs.Phase7.DequeueBatteryC

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.Dequeue
open CatsEffectInLean.Proofs.Phase7.Dequeue
open CatsEffectInLean.Std.Dequeue (vcode)

set_option maxRecDepth 100000 in
/-- Variant `vcode 0 0`. -/
theorem offer_raises : ¬ PqSeqSpecV (vcode 0 0) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 0 1`. -/
theorem offer_hangs : ¬ PqSeqSpecV (vcode 0 1) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 0 2`. -/
theorem offer_drops : ¬ PqSeqSpecV (vcode 0 2) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 0 3`. -/
theorem offer_doubles : ¬ PqSeqSpecV (vcode 0 3) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 1 0`. -/
theorem tryOffer_raises : ¬ PqSeqSpecV (vcode 1 0) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 1 1`. -/
theorem tryOffer_hangs : ¬ PqSeqSpecV (vcode 1 1) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 1 2`. -/
theorem tryOffer_drops : ¬ PqSeqSpecV (vcode 1 2) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 1 3`. -/
theorem tryOffer_doubles : ¬ PqSeqSpecV (vcode 1 3) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 2 0`. -/
theorem take_raises : ¬ PqSeqSpecV (vcode 2 0) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 2 1`. -/
theorem take_hangs : ¬ PqSeqSpecV (vcode 2 1) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 2 2`. -/
theorem take_drops : ¬ PqSeqSpecV (vcode 2 2) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 2 3`. -/
theorem take_doubles : ¬ PqSeqSpecV (vcode 2 3) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 3 0`. -/
theorem tryTake_raises : ¬ PqSeqSpecV (vcode 3 0) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 3 1`. -/
theorem tryTake_hangs : ¬ PqSeqSpecV (vcode 3 1) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 3 2`. -/
theorem tryTake_drops : ¬ PqSeqSpecV (vcode 3 2) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 3 3`. -/
theorem tryTake_doubles : ¬ PqSeqSpecV (vcode 3 3) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 4 0`. -/
theorem size_raises : ¬ PqSeqSpecV (vcode 4 0) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 4 1`. -/
theorem size_hangs : ¬ PqSeqSpecV (vcode 4 1) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 5 0`. -/
theorem tryOfferN_raises : ¬ PqSeqSpecV (vcode 5 0) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 5 1`. -/
theorem tryOfferN_hangs : ¬ PqSeqSpecV (vcode 5 1) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 5 2`. -/
theorem tryOfferN_drops : ¬ PqSeqSpecV (vcode 5 2) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 5 3`. -/
theorem tryOfferN_doubles : ¬ PqSeqSpecV (vcode 5 3) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 6 0`. -/
theorem tryTakeN_raises : ¬ PqSeqSpecV (vcode 6 0) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 6 1`. -/
theorem tryTakeN_hangs : ¬ PqSeqSpecV (vcode 6 1) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 6 2`. -/
theorem tryTakeN_drops : ¬ PqSeqSpecV (vcode 6 2) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 6 3`. -/
theorem tryTakeN_doubles : ¬ PqSeqSpecV (vcode 6 3) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 7 0`. -/
theorem bounded_raises : ¬ PqSeqSpecV (vcode 7 0) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 7 1`. -/
theorem bounded_hangs : ¬ PqSeqSpecV (vcode 7 1) :=
  pq_breaks _ (.pq 10) pqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 8 0`. -/
theorem unbounded_raises : ¬ PqSeqSpecV (vcode 8 0) :=
  pq_breaks _ .pqU pqAllScript (.inr rfl) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 8 1`. -/
theorem unbounded_hangs : ¬ PqSeqSpecV (vcode 8 1) :=
  pq_breaks _ .pqU pqAllScript (.inr rfl) (by decide) (by decide) (by decide +kernel)

/-- All rows of this module (one conjunct per row). -/
theorem all_checks :
    ¬ PqSeqSpecV (vcode 0 0) ∧
    ¬ PqSeqSpecV (vcode 0 1) ∧
    ¬ PqSeqSpecV (vcode 0 2) ∧
    ¬ PqSeqSpecV (vcode 0 3) ∧
    ¬ PqSeqSpecV (vcode 1 0) ∧
    ¬ PqSeqSpecV (vcode 1 1) ∧
    ¬ PqSeqSpecV (vcode 1 2) ∧
    ¬ PqSeqSpecV (vcode 1 3) ∧
    ¬ PqSeqSpecV (vcode 2 0) ∧
    ¬ PqSeqSpecV (vcode 2 1) ∧
    ¬ PqSeqSpecV (vcode 2 2) ∧
    ¬ PqSeqSpecV (vcode 2 3) ∧
    ¬ PqSeqSpecV (vcode 3 0) ∧
    ¬ PqSeqSpecV (vcode 3 1) ∧
    ¬ PqSeqSpecV (vcode 3 2) ∧
    ¬ PqSeqSpecV (vcode 3 3) ∧
    ¬ PqSeqSpecV (vcode 4 0) ∧
    ¬ PqSeqSpecV (vcode 4 1) ∧
    ¬ PqSeqSpecV (vcode 5 0) ∧
    ¬ PqSeqSpecV (vcode 5 1) ∧
    ¬ PqSeqSpecV (vcode 5 2) ∧
    ¬ PqSeqSpecV (vcode 5 3) ∧
    ¬ PqSeqSpecV (vcode 6 0) ∧
    ¬ PqSeqSpecV (vcode 6 1) ∧
    ¬ PqSeqSpecV (vcode 6 2) ∧
    ¬ PqSeqSpecV (vcode 6 3) ∧
    ¬ PqSeqSpecV (vcode 7 0) ∧
    ¬ PqSeqSpecV (vcode 7 1) ∧
    ¬ PqSeqSpecV (vcode 8 0) ∧
    ¬ PqSeqSpecV (vcode 8 1) :=
  ⟨offer_raises, offer_hangs, offer_drops, offer_doubles, tryOffer_raises, tryOffer_hangs, tryOffer_drops, tryOffer_doubles, take_raises, take_hangs, take_drops, take_doubles, tryTake_raises, tryTake_hangs, tryTake_drops, tryTake_doubles, size_raises, size_hangs, tryOfferN_raises, tryOfferN_hangs, tryOfferN_drops, tryOfferN_doubles, tryTakeN_raises, tryTakeN_hangs, tryTakeN_drops, tryTakeN_doubles, bounded_raises, bounded_hangs, unbounded_raises, unbounded_hangs⟩

end CatsEffectInLean.Proofs.Phase7.DequeueBatteryC
