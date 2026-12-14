import CatsEffectInLean.Proofs.Phase7.AtomicCellDefs

/-!
# `AtomicCell`: satisfiability witnesses, wrong-function tests, battery table (Phase 7, track A)

Decision 53: for each statement of `Props/Phase7/AtomicCell.lean`, one input meets every hypothesis
and reaches the interesting case of the conclusion (kernel-checked, `decide +kernel`; lean_lib
`HeavyProofs`, decision 69). Review rubric (wrong-function test): a wrong variant of the mirror breaks the
statement on a well-formed input.

| Statement | Witness (interesting case) | Wrong function |
|---|---|---|
| `acSeqSpec` | `evalModify` (`of`, `AsyncImpl`) and a raising `evalGetAndUpdate` (`empty`, `ConcurrentImpl`): done, the specified trace (`seq_sat`); every operation alone (`v0_*`) | battery below (46 variants) |
| `acExclusive` | `AtomicCellWitnessConc.excl_sat`: `u0` meets `UserOK`; one counted `evalUpdate` runs: `highest = 1` | `excl_nolock`: variant 100 (no lock), two counted effects at once, `highest = 2` |
| `acNoLostUpdate` | `AtomicCellWitnessConc.nlu_sat`: `+1` uses and a reader, all joined: done `Succeeded`, the conclusion holds | `nlu_update_drops`: `update` drops (`vcode 4 2`) |
| `acTwin` | `AtomicCellWitnessConc.twin_sat`: `u0`; a counted `evalUpdate`: both implementations halt with the same summary and trace | one-sided: `AtomicCellTwin.twin_oneSided` (`ConcurrentImpl.get` drops, `oneSided + vcode 0 2`; `AsyncImpl` halts `Succeeded(5)`, a certificate of all 559 `ConcurrentImpl` states has no `Succeeded(5)`). Two-sided variants (the battery: `opIO` applies `v` to both implementations) meet `acTwin` by design; the companions `acSeqSpec` (battery, both `k`), `acNoLostUpdate` and `acExclusive` reject them (review batch 19, C2) |

## Decision 63 battery (`Proofs/Phase7/AtomicCellBattery{A,B,C}.lean`)

Every variant breaks `acSeqSpec` on a one-operation script (cell `of(5)`; `empty`: `M.empty = 5`,
`fac = 1`), fuel 100, FIFO schedule:

| Operation | raises | hangs | drops | doubles |
|---|---|---|---|---|
| `get` | `get_raises` (answer `Left`) | `get_hangs` (blocked) | `get_drops` (answer `()`) | meaningless: no effect |
| `set` | `set_raises` | `set_hangs` | `set_drops` (final 5, not 7) | meaningless: `set(a)` twice is `set(a)` |
| `modify` | `modify_raises` | `modify_hangs` | `modify_drops` (final 5) | `modify_doubles` (final 9, answer 7) |
| `evalModify` | `evalModify_raises` | `evalModify_hangs` | `evalModify_drops` | `evalModify_doubles` (two markers) |
| `update` | `update_raises` | `update_hangs` | `update_drops` | `update_doubles` |
| `evalUpdate` | `evalUpdate_raises` | `evalUpdate_hangs` | `evalUpdate_drops` | `evalUpdate_doubles` |
| `getAndUpdate` | `getAndUpdate_raises` | `getAndUpdate_hangs` | `getAndUpdate_drops` | `getAndUpdate_doubles` |
| `evalGetAndUpdate` | `evalGetAndUpdate_raises` | `evalGetAndUpdate_hangs` | `evalGetAndUpdate_drops` | `evalGetAndUpdate_doubles` |
| `updateAndGet` | `updateAndGet_raises` | `updateAndGet_hangs` | `updateAndGet_drops` | `updateAndGet_doubles` |
| `evalUpdateAndGet` | `evalUpdateAndGet_raises` | `evalUpdateAndGet_hangs` | `evalUpdateAndGet_drops` | `evalUpdateAndGet_doubles` |
| `getAndSet` | `getAndSet_raises` | `getAndSet_hangs` | `getAndSet_drops` (final 5) | `getAndSet_doubles` (answer 7, not 5) |
| `of` | `of_raises` (root `Errored`) | `of_hangs` | meaningless: only the allocation | meaningless |
| `empty` | `empty_raises` | `empty_hangs` | meaningless | meaningless |

`v0_*`: Cats Effect v3.7.1 (variant 0) meets the specification on every battery input. The companion
success claims (decision 63, item 3) of the safety statement `acExclusive` are `acSeqSpec` and
`acNoLostUpdate` (both claim that the root ends `Succeeded`).
-/

namespace CatsEffectInLean.Proofs.Phase7.AtomicCellWitness

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.AtomicCell
open CatsEffectInLean.Proofs.Phase7.AtomicCellDefs
open CatsEffectInLean.Std.AtomicCell (AL vcode)

def f (b : BH) : Val := .fn b.id

/-! Cats Effect v3.7.1 (variant 0) on every battery input (`v0_*`). -/

set_option maxRecDepth 100000 in
theorem v0_get : seqGood 0 0 0 5 [⟨0, .unit⟩] 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem v0_set : seqGood 0 0 0 5 [⟨1, .nat 7⟩] 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem v0_modify : seqGood 0 0 0 5 [⟨2, f (.modP 2)⟩] 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem v0_evalModify : seqGood 0 0 0 5 [⟨3, f (.effFn 0 2 1)⟩] 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem v0_update : seqGood 0 0 0 5 [⟨4, f (.addP 2)⟩] 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem v0_evalUpdate : seqGood 0 0 0 5 [⟨5, f (.effFn 0 2 0)⟩] 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem v0_getAndUpdate : seqGood 0 0 0 5 [⟨6, f (.addP 2)⟩] 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem v0_evalGetAndUpdate : seqGood 0 0 0 5 [⟨7, f (.effFn 0 2 0)⟩] 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem v0_updateAndGet : seqGood 0 0 0 5 [⟨8, f (.addP 2)⟩] 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem v0_evalUpdateAndGet : seqGood 0 0 0 5 [⟨9, f (.effFn 0 2 0)⟩] 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem v0_getAndSet : seqGood 0 0 0 5 [⟨10, .nat 7⟩] 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem v0_empty : seqGood 0 0 1 5 [⟨0, .unit⟩] 100 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- `acSeqSpec` is not vacuous (decision 53): the hypotheses hold and the run halts as specified,
also for `ConcurrentImpl` with `empty` (an effect that raises, then the documented answer). -/
theorem seq_sat :
    (seqSpec 5 [⟨3, f (.effFn 0 2 1)⟩]).isSome = true ∧ seqGood 0 0 0 5 [⟨3, f (.effFn 0 2 1)⟩] 100 = true ∧
    (seqSpec 5 [⟨7, f (.effFn 1 1 2)⟩]).isSome = true ∧ seqGood 0 1 1 5 [⟨7, f (.effFn 1 1 2)⟩] 100 = true :=
  ⟨by decide, by decide +kernel, by decide, by decide +kernel⟩

/-- Every check of this module. -/
theorem all_checks :
    (seqSpec 5 [⟨3, f (.effFn 0 2 1)⟩]).isSome = true ∧ seqGood 0 0 0 5 [⟨3, f (.effFn 0 2 1)⟩] 100 = true ∧
    (seqSpec 5 [⟨7, f (.effFn 1 1 2)⟩]).isSome = true ∧ seqGood 0 1 1 5 [⟨7, f (.effFn 1 1 2)⟩] 100 = true :=
  seq_sat

end CatsEffectInLean.Proofs.Phase7.AtomicCellWitness
