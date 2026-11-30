import CatsEffectInLean.Proofs.Phase7.AtomicCellDefs

/-!
# `AtomicCell` decision 63 battery, part B (Phase 7, track A)

Each theorem: the mirror variant (`Std/AtomicCell.lean`, `vcode i w`: operation `i`, wrong kind `w` =
raises, hangs, drops, doubles) breaks `acSeqSpec` on one script (cell `of(5)`, `AsyncImpl`; `empty`:
`fac = 1`), kernel-checked (`decide +kernel`, fuel 100, FIFO schedule). The table is in
`Proofs/Phase7/AtomicCellWitness.lean`. Kernel runs: in lean_lib `HeavyProofs` (decision 69; not the default build).
-/

namespace CatsEffectInLean.Proofs.Phase7.AtomicCellBatteryB

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.AtomicCell
open CatsEffectInLean.Proofs.Phase7.AtomicCellDefs
open CatsEffectInLean.Std.AtomicCell (vcode)

/-- A behaviour as a function value. -/
def f (b : BH) : Val := .fn b.id

set_option maxRecDepth 100000 in
/-- `update` raises (variant `vcode 4 0`). -/
theorem update_raises : ¬ acSeqSpecV (vcode 4 0) :=
  breaks_of_seqBad _ 0 0 5 [⟨4, f (.addP 2)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `update` hangs (variant `vcode 4 1`). -/
theorem update_hangs : ¬ acSeqSpecV (vcode 4 1) :=
  breaks_of_seqBad _ 0 0 5 [⟨4, f (.addP 2)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `update` drops (variant `vcode 4 2`). -/
theorem update_drops : ¬ acSeqSpecV (vcode 4 2) :=
  breaks_of_seqBad _ 0 0 5 [⟨4, f (.addP 2)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `update` doubles (variant `vcode 4 3`). -/
theorem update_doubles : ¬ acSeqSpecV (vcode 4 3) :=
  breaks_of_seqBad _ 0 0 5 [⟨4, f (.addP 2)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `evalUpdate` raises (variant `vcode 5 0`). -/
theorem evalUpdate_raises : ¬ acSeqSpecV (vcode 5 0) :=
  breaks_of_seqBad _ 0 0 5 [⟨5, f (.effFn 0 2 0)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `evalUpdate` hangs (variant `vcode 5 1`). -/
theorem evalUpdate_hangs : ¬ acSeqSpecV (vcode 5 1) :=
  breaks_of_seqBad _ 0 0 5 [⟨5, f (.effFn 0 2 0)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `evalUpdate` drops (variant `vcode 5 2`). -/
theorem evalUpdate_drops : ¬ acSeqSpecV (vcode 5 2) :=
  breaks_of_seqBad _ 0 0 5 [⟨5, f (.effFn 0 2 0)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `evalUpdate` doubles (variant `vcode 5 3`). -/
theorem evalUpdate_doubles : ¬ acSeqSpecV (vcode 5 3) :=
  breaks_of_seqBad _ 0 0 5 [⟨5, f (.effFn 0 2 0)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `getAndUpdate` raises (variant `vcode 6 0`). -/
theorem getAndUpdate_raises : ¬ acSeqSpecV (vcode 6 0) :=
  breaks_of_seqBad _ 0 0 5 [⟨6, f (.addP 2)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `getAndUpdate` hangs (variant `vcode 6 1`). -/
theorem getAndUpdate_hangs : ¬ acSeqSpecV (vcode 6 1) :=
  breaks_of_seqBad _ 0 0 5 [⟨6, f (.addP 2)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `getAndUpdate` drops (variant `vcode 6 2`). -/
theorem getAndUpdate_drops : ¬ acSeqSpecV (vcode 6 2) :=
  breaks_of_seqBad _ 0 0 5 [⟨6, f (.addP 2)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `getAndUpdate` doubles (variant `vcode 6 3`). -/
theorem getAndUpdate_doubles : ¬ acSeqSpecV (vcode 6 3) :=
  breaks_of_seqBad _ 0 0 5 [⟨6, f (.addP 2)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `evalGetAndUpdate` raises (variant `vcode 7 0`). -/
theorem evalGetAndUpdate_raises : ¬ acSeqSpecV (vcode 7 0) :=
  breaks_of_seqBad _ 0 0 5 [⟨7, f (.effFn 0 2 0)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `evalGetAndUpdate` hangs (variant `vcode 7 1`). -/
theorem evalGetAndUpdate_hangs : ¬ acSeqSpecV (vcode 7 1) :=
  breaks_of_seqBad _ 0 0 5 [⟨7, f (.effFn 0 2 0)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `evalGetAndUpdate` drops (variant `vcode 7 2`). -/
theorem evalGetAndUpdate_drops : ¬ acSeqSpecV (vcode 7 2) :=
  breaks_of_seqBad _ 0 0 5 [⟨7, f (.effFn 0 2 0)⟩] 100 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `evalGetAndUpdate` doubles (variant `vcode 7 3`). -/
theorem evalGetAndUpdate_doubles : ¬ acSeqSpecV (vcode 7 3) :=
  breaks_of_seqBad _ 0 0 5 [⟨7, f (.effFn 0 2 0)⟩] 100 (by decide) (by decide) (by decide +kernel)

/-- Every row of this part. -/
theorem all_checks :
    ¬ acSeqSpecV (vcode 4 0) ∧
    ¬ acSeqSpecV (vcode 4 1) ∧
    ¬ acSeqSpecV (vcode 4 2) ∧
    ¬ acSeqSpecV (vcode 4 3) ∧
    ¬ acSeqSpecV (vcode 5 0) ∧
    ¬ acSeqSpecV (vcode 5 1) ∧
    ¬ acSeqSpecV (vcode 5 2) ∧
    ¬ acSeqSpecV (vcode 5 3) ∧
    ¬ acSeqSpecV (vcode 6 0) ∧
    ¬ acSeqSpecV (vcode 6 1) ∧
    ¬ acSeqSpecV (vcode 6 2) ∧
    ¬ acSeqSpecV (vcode 6 3) ∧
    ¬ acSeqSpecV (vcode 7 0) ∧
    ¬ acSeqSpecV (vcode 7 1) ∧
    ¬ acSeqSpecV (vcode 7 2) ∧
    ¬ acSeqSpecV (vcode 7 3) :=
  ⟨update_raises, update_hangs, update_drops, update_doubles, evalUpdate_raises, evalUpdate_hangs, evalUpdate_drops, evalUpdate_doubles, getAndUpdate_raises, getAndUpdate_hangs, getAndUpdate_drops, getAndUpdate_doubles, evalGetAndUpdate_raises, evalGetAndUpdate_hangs, evalGetAndUpdate_drops, evalGetAndUpdate_doubles⟩

end CatsEffectInLean.Proofs.Phase7.AtomicCellBatteryB
