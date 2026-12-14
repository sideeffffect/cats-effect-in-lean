import CatsEffectInLean.Proofs.Phase7.DequeueDefs

/-!
# `Dequeue` decision 63 battery, part B (Phase 7, track D)

Each theorem: the mirror variant (`Std/Dequeue.lean`, `vcode i w`: operation `i` (`DOp.idx`), wrong kind
`w` = raises, hangs, drops, doubles) breaks `dqSeqSpec` on `dqAllScript` (`bounded(10)`; the
`unbounded` factory: `Dequeue.unbounded`). `size` drops/doubles are meaningless (a read: the drop
answers the real size, a second read is not observable); the factories have no drop/double.
Kernel runs (`decide +kernel`, fuel 3000, default schedule; about 17 s and 3 GB each): in lean_lib
`HeavyProofs` (decision 69; not the default build). The table is in `wiki/cats-effect/dequeue-pqueue-model.md`.
-/

namespace CatsEffectInLean.Proofs.Phase7.DequeueBatteryB

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.Dequeue
open CatsEffectInLean.Proofs.Phase7.Dequeue
open CatsEffectInLean.Std.Dequeue (vcode)

set_option maxRecDepth 100000 in
/-- Variant `vcode 7 0`. -/
theorem tryTakeFront_raises : ¬ DqSeqSpecV (vcode 7 0) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 7 1`. -/
theorem tryTakeFront_hangs : ¬ DqSeqSpecV (vcode 7 1) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 7 2`. -/
theorem tryTakeFront_drops : ¬ DqSeqSpecV (vcode 7 2) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 7 3`. -/
theorem tryTakeFront_doubles : ¬ DqSeqSpecV (vcode 7 3) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 8 0`. -/
theorem reverse_raises : ¬ DqSeqSpecV (vcode 8 0) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 8 1`. -/
theorem reverse_hangs : ¬ DqSeqSpecV (vcode 8 1) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 8 2`. -/
theorem reverse_drops : ¬ DqSeqSpecV (vcode 8 2) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 8 3`. -/
theorem reverse_doubles : ¬ DqSeqSpecV (vcode 8 3) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 9 0`. -/
theorem size_raises : ¬ DqSeqSpecV (vcode 9 0) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 9 1`. -/
theorem size_hangs : ¬ DqSeqSpecV (vcode 9 1) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 10 0`. -/
theorem tryOfferBackN_raises : ¬ DqSeqSpecV (vcode 10 0) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 10 1`. -/
theorem tryOfferBackN_hangs : ¬ DqSeqSpecV (vcode 10 1) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 10 2`. -/
theorem tryOfferBackN_drops : ¬ DqSeqSpecV (vcode 10 2) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 10 3`. -/
theorem tryOfferBackN_doubles : ¬ DqSeqSpecV (vcode 10 3) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 11 0`. -/
theorem tryOfferFrontN_raises : ¬ DqSeqSpecV (vcode 11 0) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 11 1`. -/
theorem tryOfferFrontN_hangs : ¬ DqSeqSpecV (vcode 11 1) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 11 2`. -/
theorem tryOfferFrontN_drops : ¬ DqSeqSpecV (vcode 11 2) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 11 3`. -/
theorem tryOfferFrontN_doubles : ¬ DqSeqSpecV (vcode 11 3) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 12 0`. -/
theorem tryTakeBackN_raises : ¬ DqSeqSpecV (vcode 12 0) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 12 1`. -/
theorem tryTakeBackN_hangs : ¬ DqSeqSpecV (vcode 12 1) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 12 2`. -/
theorem tryTakeBackN_drops : ¬ DqSeqSpecV (vcode 12 2) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 12 3`. -/
theorem tryTakeBackN_doubles : ¬ DqSeqSpecV (vcode 12 3) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 13 0`. -/
theorem tryTakeFrontN_raises : ¬ DqSeqSpecV (vcode 13 0) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 13 1`. -/
theorem tryTakeFrontN_hangs : ¬ DqSeqSpecV (vcode 13 1) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 13 2`. -/
theorem tryTakeFrontN_drops : ¬ DqSeqSpecV (vcode 13 2) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 13 3`. -/
theorem tryTakeFrontN_doubles : ¬ DqSeqSpecV (vcode 13 3) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 14 0`. -/
theorem bounded_raises : ¬ DqSeqSpecV (vcode 14 0) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 14 1`. -/
theorem bounded_hangs : ¬ DqSeqSpecV (vcode 14 1) :=
  dq_breaks _ (.dq 10) dqAllScript (.inl ⟨10, rfl⟩) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 15 0`. -/
theorem unbounded_raises : ¬ DqSeqSpecV (vcode 15 0) :=
  dq_breaks _ .dqU dqAllScript (.inr rfl) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- Variant `vcode 15 1`. -/
theorem unbounded_hangs : ¬ DqSeqSpecV (vcode 15 1) :=
  dq_breaks _ .dqU dqAllScript (.inr rfl) (by decide) (by decide +kernel)

/-- All rows of this module (one conjunct per row). -/
theorem all_checks :
    ¬ DqSeqSpecV (vcode 7 0) ∧
    ¬ DqSeqSpecV (vcode 7 1) ∧
    ¬ DqSeqSpecV (vcode 7 2) ∧
    ¬ DqSeqSpecV (vcode 7 3) ∧
    ¬ DqSeqSpecV (vcode 8 0) ∧
    ¬ DqSeqSpecV (vcode 8 1) ∧
    ¬ DqSeqSpecV (vcode 8 2) ∧
    ¬ DqSeqSpecV (vcode 8 3) ∧
    ¬ DqSeqSpecV (vcode 9 0) ∧
    ¬ DqSeqSpecV (vcode 9 1) ∧
    ¬ DqSeqSpecV (vcode 10 0) ∧
    ¬ DqSeqSpecV (vcode 10 1) ∧
    ¬ DqSeqSpecV (vcode 10 2) ∧
    ¬ DqSeqSpecV (vcode 10 3) ∧
    ¬ DqSeqSpecV (vcode 11 0) ∧
    ¬ DqSeqSpecV (vcode 11 1) ∧
    ¬ DqSeqSpecV (vcode 11 2) ∧
    ¬ DqSeqSpecV (vcode 11 3) ∧
    ¬ DqSeqSpecV (vcode 12 0) ∧
    ¬ DqSeqSpecV (vcode 12 1) ∧
    ¬ DqSeqSpecV (vcode 12 2) ∧
    ¬ DqSeqSpecV (vcode 12 3) ∧
    ¬ DqSeqSpecV (vcode 13 0) ∧
    ¬ DqSeqSpecV (vcode 13 1) ∧
    ¬ DqSeqSpecV (vcode 13 2) ∧
    ¬ DqSeqSpecV (vcode 13 3) ∧
    ¬ DqSeqSpecV (vcode 14 0) ∧
    ¬ DqSeqSpecV (vcode 14 1) ∧
    ¬ DqSeqSpecV (vcode 15 0) ∧
    ¬ DqSeqSpecV (vcode 15 1) :=
  ⟨tryTakeFront_raises, tryTakeFront_hangs, tryTakeFront_drops, tryTakeFront_doubles, reverse_raises, reverse_hangs, reverse_drops, reverse_doubles, size_raises, size_hangs, tryOfferBackN_raises, tryOfferBackN_hangs, tryOfferBackN_drops, tryOfferBackN_doubles, tryOfferFrontN_raises, tryOfferFrontN_hangs, tryOfferFrontN_drops, tryOfferFrontN_doubles, tryTakeBackN_raises, tryTakeBackN_hangs, tryTakeBackN_drops, tryTakeBackN_doubles, tryTakeFrontN_raises, tryTakeFrontN_hangs, tryTakeFrontN_drops, tryTakeFrontN_doubles, bounded_raises, bounded_hangs, unbounded_raises, unbounded_hangs⟩

end CatsEffectInLean.Proofs.Phase7.DequeueBatteryB
