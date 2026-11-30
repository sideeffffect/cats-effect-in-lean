import CatsEffectInLean.Proofs.Phase7.AtomicCellDefs

/-!
# `AtomicCell` decision 63 battery, part A (Phase 7, track A)

Each theorem: the mirror variant (`Std/AtomicCell.lean`, `vcode i w`: operation `i`, wrong kind `w` =
raises, hangs, drops, doubles) breaks `acSeqSpec` on one script (cell `of(5)`, `AsyncImpl`; `empty`:
`fac = 1`), kernel-checked (`decide +kernel`, fuel 100, FIFO schedule). The table is in
`Proofs/Phase7/AtomicCellWitness.lean`. Kernel runs: in lean_lib `HeavyProofs` (decision 69; not the default build).
-/

namespace CatsEffectInLean.Proofs.Phase7.AtomicCellBatteryA

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.AtomicCell
open CatsEffectInLean.Proofs.Phase7.AtomicCellDefs
open CatsEffectInLean.Std.AtomicCell (vcode)

/-- A behaviour as a function value. -/
def f (b : BH) : Val := .fn b.id

set_option maxRecDepth 100000 in
/-- `get` raises (variant `vcode 0 0`). -/
theorem get_raises : ¬ acSeqSpecV (vcode 0 0) :=
  breaks_of_seqBad _ 0 0 5 [⟨0, .unit⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `get` hangs (variant `vcode 0 1`). -/
theorem get_hangs : ¬ acSeqSpecV (vcode 0 1) :=
  breaks_of_seqBad _ 0 0 5 [⟨0, .unit⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `get` drops (variant `vcode 0 2`). -/
theorem get_drops : ¬ acSeqSpecV (vcode 0 2) :=
  breaks_of_seqBad _ 0 0 5 [⟨0, .unit⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `set` raises (variant `vcode 1 0`). -/
theorem set_raises : ¬ acSeqSpecV (vcode 1 0) :=
  breaks_of_seqBad _ 0 0 5 [⟨1, .nat 7⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `set` hangs (variant `vcode 1 1`). -/
theorem set_hangs : ¬ acSeqSpecV (vcode 1 1) :=
  breaks_of_seqBad _ 0 0 5 [⟨1, .nat 7⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `set` drops (variant `vcode 1 2`). -/
theorem set_drops : ¬ acSeqSpecV (vcode 1 2) :=
  breaks_of_seqBad _ 0 0 5 [⟨1, .nat 7⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `modify` raises (variant `vcode 2 0`). -/
theorem modify_raises : ¬ acSeqSpecV (vcode 2 0) :=
  breaks_of_seqBad _ 0 0 5 [⟨2, f (.modP 2)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `modify` hangs (variant `vcode 2 1`). -/
theorem modify_hangs : ¬ acSeqSpecV (vcode 2 1) :=
  breaks_of_seqBad _ 0 0 5 [⟨2, f (.modP 2)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `modify` drops (variant `vcode 2 2`). -/
theorem modify_drops : ¬ acSeqSpecV (vcode 2 2) :=
  breaks_of_seqBad _ 0 0 5 [⟨2, f (.modP 2)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `modify` doubles (variant `vcode 2 3`). -/
theorem modify_doubles : ¬ acSeqSpecV (vcode 2 3) :=
  breaks_of_seqBad _ 0 0 5 [⟨2, f (.modP 2)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `evalModify` raises (variant `vcode 3 0`). -/
theorem evalModify_raises : ¬ acSeqSpecV (vcode 3 0) :=
  breaks_of_seqBad _ 0 0 5 [⟨3, f (.effFn 0 2 1)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `evalModify` hangs (variant `vcode 3 1`). -/
theorem evalModify_hangs : ¬ acSeqSpecV (vcode 3 1) :=
  breaks_of_seqBad _ 0 0 5 [⟨3, f (.effFn 0 2 1)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `evalModify` drops (variant `vcode 3 2`). -/
theorem evalModify_drops : ¬ acSeqSpecV (vcode 3 2) :=
  breaks_of_seqBad _ 0 0 5 [⟨3, f (.effFn 0 2 1)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `evalModify` doubles (variant `vcode 3 3`). -/
theorem evalModify_doubles : ¬ acSeqSpecV (vcode 3 3) :=
  breaks_of_seqBad _ 0 0 5 [⟨3, f (.effFn 0 2 1)⟩] 100 (by decide) (by decide) (by decide +kernel)

/-- Every row of this part. -/
theorem all_checks :
    ¬ acSeqSpecV (vcode 0 0) ∧
    ¬ acSeqSpecV (vcode 0 1) ∧
    ¬ acSeqSpecV (vcode 0 2) ∧
    ¬ acSeqSpecV (vcode 1 0) ∧
    ¬ acSeqSpecV (vcode 1 1) ∧
    ¬ acSeqSpecV (vcode 1 2) ∧
    ¬ acSeqSpecV (vcode 2 0) ∧
    ¬ acSeqSpecV (vcode 2 1) ∧
    ¬ acSeqSpecV (vcode 2 2) ∧
    ¬ acSeqSpecV (vcode 2 3) ∧
    ¬ acSeqSpecV (vcode 3 0) ∧
    ¬ acSeqSpecV (vcode 3 1) ∧
    ¬ acSeqSpecV (vcode 3 2) ∧
    ¬ acSeqSpecV (vcode 3 3) :=
  ⟨get_raises, get_hangs, get_drops, set_raises, set_hangs, set_drops, modify_raises, modify_hangs, modify_drops, modify_doubles, evalModify_raises, evalModify_hangs, evalModify_drops, evalModify_doubles⟩

end CatsEffectInLean.Proofs.Phase7.AtomicCellBatteryA
