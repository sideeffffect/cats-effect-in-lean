import CatsEffectInLean.Proofs.Phase7.AtomicCellDefs

/-!
# `AtomicCell` decision 63 battery, part C (Phase 7, track A)

Each theorem: the mirror variant (`Std/AtomicCell.lean`, `vcode i w`: operation `i`, wrong kind `w` =
raises, hangs, drops, doubles) breaks `acSeqSpec` on one script (cell `of(5)`, `AsyncImpl`; `empty`:
`fac = 1`), kernel-checked (`decide +kernel`, fuel 100, FIFO schedule). The table is in
`Proofs/Phase7/AtomicCellWitness.lean`. Kernel runs: in lean_lib `HeavyProofs` (decision 69; not the default build).
-/

namespace CatsEffectInLean.Proofs.Phase7.AtomicCellBatteryC

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.AtomicCell
open CatsEffectInLean.Proofs.Phase7.AtomicCellDefs
open CatsEffectInLean.Std.AtomicCell (vcode)

/-- A behaviour as a function value. -/
def f (b : BH) : Val := .fn b.id

set_option maxRecDepth 100000 in
/-- `updateAndGet` raises (variant `vcode 8 0`). -/
theorem updateAndGet_raises : ¬ acSeqSpecV (vcode 8 0) :=
  breaks_of_seqBad _ 0 0 5 [⟨8, f (.addP 2)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `updateAndGet` hangs (variant `vcode 8 1`). -/
theorem updateAndGet_hangs : ¬ acSeqSpecV (vcode 8 1) :=
  breaks_of_seqBad _ 0 0 5 [⟨8, f (.addP 2)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `updateAndGet` drops (variant `vcode 8 2`). -/
theorem updateAndGet_drops : ¬ acSeqSpecV (vcode 8 2) :=
  breaks_of_seqBad _ 0 0 5 [⟨8, f (.addP 2)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `updateAndGet` doubles (variant `vcode 8 3`). -/
theorem updateAndGet_doubles : ¬ acSeqSpecV (vcode 8 3) :=
  breaks_of_seqBad _ 0 0 5 [⟨8, f (.addP 2)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `evalUpdateAndGet` raises (variant `vcode 9 0`). -/
theorem evalUpdateAndGet_raises : ¬ acSeqSpecV (vcode 9 0) :=
  breaks_of_seqBad _ 0 0 5 [⟨9, f (.effFn 0 2 0)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `evalUpdateAndGet` hangs (variant `vcode 9 1`). -/
theorem evalUpdateAndGet_hangs : ¬ acSeqSpecV (vcode 9 1) :=
  breaks_of_seqBad _ 0 0 5 [⟨9, f (.effFn 0 2 0)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `evalUpdateAndGet` drops (variant `vcode 9 2`). -/
theorem evalUpdateAndGet_drops : ¬ acSeqSpecV (vcode 9 2) :=
  breaks_of_seqBad _ 0 0 5 [⟨9, f (.effFn 0 2 0)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `evalUpdateAndGet` doubles (variant `vcode 9 3`). -/
theorem evalUpdateAndGet_doubles : ¬ acSeqSpecV (vcode 9 3) :=
  breaks_of_seqBad _ 0 0 5 [⟨9, f (.effFn 0 2 0)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `getAndSet` raises (variant `vcode 10 0`). -/
theorem getAndSet_raises : ¬ acSeqSpecV (vcode 10 0) :=
  breaks_of_seqBad _ 0 0 5 [⟨10, .nat 7⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `getAndSet` hangs (variant `vcode 10 1`). -/
theorem getAndSet_hangs : ¬ acSeqSpecV (vcode 10 1) :=
  breaks_of_seqBad _ 0 0 5 [⟨10, .nat 7⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `getAndSet` drops (variant `vcode 10 2`). -/
theorem getAndSet_drops : ¬ acSeqSpecV (vcode 10 2) :=
  breaks_of_seqBad _ 0 0 5 [⟨10, .nat 7⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `getAndSet` doubles (variant `vcode 10 3`). -/
theorem getAndSet_doubles : ¬ acSeqSpecV (vcode 10 3) :=
  breaks_of_seqBad _ 0 0 5 [⟨10, .nat 7⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `of` raises (variant `vcode 11 0`). -/
theorem of_raises : ¬ acSeqSpecV (vcode 11 0) :=
  breaks_of_seqBad _ 0 0 5 [⟨0, .unit⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `of` hangs (variant `vcode 11 1`). -/
theorem of_hangs : ¬ acSeqSpecV (vcode 11 1) :=
  breaks_of_seqBad _ 0 0 5 [⟨0, .unit⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `empty` raises (variant `vcode 12 0`). -/
theorem empty_raises : ¬ acSeqSpecV (vcode 12 0) :=
  breaks_of_seqBad _ 0 1 5 [⟨0, .unit⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `empty` hangs (variant `vcode 12 1`). -/
theorem empty_hangs : ¬ acSeqSpecV (vcode 12 1) :=
  breaks_of_seqBad _ 0 1 5 [⟨0, .unit⟩] 100 (by decide) (by decide) (by decide +kernel)

/-- Every row of this part. -/
theorem all_checks :
    ¬ acSeqSpecV (vcode 8 0) ∧
    ¬ acSeqSpecV (vcode 8 1) ∧
    ¬ acSeqSpecV (vcode 8 2) ∧
    ¬ acSeqSpecV (vcode 8 3) ∧
    ¬ acSeqSpecV (vcode 9 0) ∧
    ¬ acSeqSpecV (vcode 9 1) ∧
    ¬ acSeqSpecV (vcode 9 2) ∧
    ¬ acSeqSpecV (vcode 9 3) ∧
    ¬ acSeqSpecV (vcode 10 0) ∧
    ¬ acSeqSpecV (vcode 10 1) ∧
    ¬ acSeqSpecV (vcode 10 2) ∧
    ¬ acSeqSpecV (vcode 10 3) ∧
    ¬ acSeqSpecV (vcode 11 0) ∧
    ¬ acSeqSpecV (vcode 11 1) ∧
    ¬ acSeqSpecV (vcode 12 0) ∧
    ¬ acSeqSpecV (vcode 12 1) :=
  ⟨updateAndGet_raises, updateAndGet_hangs, updateAndGet_drops, updateAndGet_doubles, evalUpdateAndGet_raises, evalUpdateAndGet_hangs, evalUpdateAndGet_drops, evalUpdateAndGet_doubles, getAndSet_raises, getAndSet_hangs, getAndSet_drops, getAndSet_doubles, of_raises, of_hangs, empty_raises, empty_hangs⟩

end CatsEffectInLean.Proofs.Phase7.AtomicCellBatteryC
