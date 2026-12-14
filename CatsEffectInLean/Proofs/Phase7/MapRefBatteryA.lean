import CatsEffectInLean.Proofs.Phase7.MapRefDefs

/-!
# `MapRef` decision 63 battery, part A (Phase 7, track M)

Each theorem: the mirror variant (`Std/MapRef.lean`, `vcode i w`: operation `i`, wrong kind `w` =
raises, hangs, drops, doubles; factories `i = 17 + f`: raises, hangs; `151`: the `access` setter
ignores the snapshot; `oneSided + x`: `x` on kinds ≠ 0 only) breaks `mrSeqSpec` on one script
(`ofConcurrentHashMap` unless named; key 0 set to `Some 5` first), kernel-checked (`decide +kernel`,
fuel 300, FIFO schedule). The table is in `Proofs/Phase7/MapRefWitness.lean`. Kernel runs: in
lean_lib `HeavyProofs` (decision 69; not the default build).
-/

namespace CatsEffectInLean.Proofs.Phase7.MapRefBatteryA

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.MapRef
open CatsEffectInLean.Proofs.Phase7.MapRefDefs
open CatsEffectInLean.Std.MapRef (vcode oneSided)

/-- A behaviour as a function value. -/
def f (b : BH) : Val := b.fn

set_option maxRecDepth 100000 in
/-- `get` raises (variant `vcode 0 0`). -/
theorem get_raises : ¬ mrSeqSpecV (vcode 0 0) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨0, 0, .unit, .unit⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `get` hangs (variant `vcode 0 1`). -/
theorem get_hangs : ¬ mrSeqSpecV (vcode 0 1) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨0, 0, .unit, .unit⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `get` drops (variant `vcode 0 2`). -/
theorem get_drops : ¬ mrSeqSpecV (vcode 0 2) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨0, 0, .unit, .unit⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `set` raises (variant `vcode 1 0`). -/
theorem set_raises : ¬ mrSeqSpecV (vcode 1 0) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨1, 0, .unit, (.some (.nat 7))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `set` hangs (variant `vcode 1 1`). -/
theorem set_hangs : ¬ mrSeqSpecV (vcode 1 1) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨1, 0, .unit, (.some (.nat 7))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `set` drops (variant `vcode 1 2`). -/
theorem set_drops : ¬ mrSeqSpecV (vcode 1 2) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨1, 0, .unit, (.some (.nat 7))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `getAndSet` raises (variant `vcode 2 0`). -/
theorem getAndSet_raises : ¬ mrSeqSpecV (vcode 2 0) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨2, 0, .unit, (.some (.nat 7))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `getAndSet` hangs (variant `vcode 2 1`). -/
theorem getAndSet_hangs : ¬ mrSeqSpecV (vcode 2 1) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨2, 0, .unit, (.some (.nat 7))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `getAndSet` drops (variant `vcode 2 2`). -/
theorem getAndSet_drops : ¬ mrSeqSpecV (vcode 2 2) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨2, 0, .unit, (.some (.nat 7))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `getAndSet` doubles (variant `vcode 2 3`). -/
theorem getAndSet_doubles : ¬ mrSeqSpecV (vcode 2 3) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨2, 0, .unit, (.some (.nat 7))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `update` raises (variant `vcode 3 0`). -/
theorem update_raises : ¬ mrSeqSpecV (vcode 3 0) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨3, 0, .unit, (f (.add 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `update` hangs (variant `vcode 3 1`). -/
theorem update_hangs : ¬ mrSeqSpecV (vcode 3 1) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨3, 0, .unit, (f (.add 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `update` drops (variant `vcode 3 2`). -/
theorem update_drops : ¬ mrSeqSpecV (vcode 3 2) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨3, 0, .unit, (f (.add 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `update` doubles (variant `vcode 3 3`). -/
theorem update_doubles : ¬ mrSeqSpecV (vcode 3 3) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨3, 0, .unit, (f (.add 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `modify` raises (variant `vcode 4 0`). -/
theorem modify_raises : ¬ mrSeqSpecV (vcode 4 0) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨4, 0, .unit, (f (.modAdd 2))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `modify` hangs (variant `vcode 4 1`). -/
theorem modify_hangs : ¬ mrSeqSpecV (vcode 4 1) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨4, 0, .unit, (f (.modAdd 2))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `modify` drops (variant `vcode 4 2`). -/
theorem modify_drops : ¬ mrSeqSpecV (vcode 4 2) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨4, 0, .unit, (f (.modAdd 2))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `modify` doubles (variant `vcode 4 3`). -/
theorem modify_doubles : ¬ mrSeqSpecV (vcode 4 3) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨4, 0, .unit, (f (.modAdd 2))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `tryUpdate` raises (variant `vcode 5 0`). -/
theorem tryUpdate_raises : ¬ mrSeqSpecV (vcode 5 0) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨5, 0, .unit, (f (.add 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `tryUpdate` hangs (variant `vcode 5 1`). -/
theorem tryUpdate_hangs : ¬ mrSeqSpecV (vcode 5 1) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨5, 0, .unit, (f (.add 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `tryUpdate` drops (variant `vcode 5 2`). -/
theorem tryUpdate_drops : ¬ mrSeqSpecV (vcode 5 2) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨5, 0, .unit, (f (.add 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `tryUpdate` doubles (variant `vcode 5 3`). -/
theorem tryUpdate_doubles : ¬ mrSeqSpecV (vcode 5 3) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨5, 0, .unit, (f (.add 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `tryModify` raises (variant `vcode 6 0`). -/
theorem tryModify_raises : ¬ mrSeqSpecV (vcode 6 0) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨6, 0, .unit, (f (.modAdd 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `tryModify` hangs (variant `vcode 6 1`). -/
theorem tryModify_hangs : ¬ mrSeqSpecV (vcode 6 1) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨6, 0, .unit, (f (.modAdd 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `tryModify` drops (variant `vcode 6 2`). -/
theorem tryModify_drops : ¬ mrSeqSpecV (vcode 6 2) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨6, 0, .unit, (f (.modAdd 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `tryModify` doubles (variant `vcode 6 3`). -/
theorem tryModify_doubles : ¬ mrSeqSpecV (vcode 6 3) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨6, 0, .unit, (f (.modAdd 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `access` raises (variant `vcode 7 0`). -/
theorem access_raises : ¬ mrSeqSpecV (vcode 7 0) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨7, 0, .unit, (.pair (.some (.nat 7)) .none)⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `access` hangs (variant `vcode 7 1`). -/
theorem access_hangs : ¬ mrSeqSpecV (vcode 7 1) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨7, 0, .unit, (.pair (.some (.nat 7)) .none)⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `access` drops (variant `vcode 7 2`). -/
theorem access_drops : ¬ mrSeqSpecV (vcode 7 2) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨7, 0, .unit, (.pair (.some (.nat 7)) .none)⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `getAndUpdate` raises (variant `vcode 8 0`). -/
theorem getAndUpdate_raises : ¬ mrSeqSpecV (vcode 8 0) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨8, 0, .unit, (f (.add 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `getAndUpdate` hangs (variant `vcode 8 1`). -/
theorem getAndUpdate_hangs : ¬ mrSeqSpecV (vcode 8 1) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨8, 0, .unit, (f (.add 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `getAndUpdate` drops (variant `vcode 8 2`). -/
theorem getAndUpdate_drops : ¬ mrSeqSpecV (vcode 8 2) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨8, 0, .unit, (f (.add 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `getAndUpdate` doubles (variant `vcode 8 3`). -/
theorem getAndUpdate_doubles : ¬ mrSeqSpecV (vcode 8 3) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨8, 0, .unit, (f (.add 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `updateAndGet` raises (variant `vcode 9 0`). -/
theorem updateAndGet_raises : ¬ mrSeqSpecV (vcode 9 0) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨9, 0, .unit, (f (.add 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `updateAndGet` hangs (variant `vcode 9 1`). -/
theorem updateAndGet_hangs : ¬ mrSeqSpecV (vcode 9 1) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨9, 0, .unit, (f (.add 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `updateAndGet` drops (variant `vcode 9 2`). -/
theorem updateAndGet_drops : ¬ mrSeqSpecV (vcode 9 2) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨9, 0, .unit, (f (.add 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `updateAndGet` doubles (variant `vcode 9 3`). -/
theorem updateAndGet_doubles : ¬ mrSeqSpecV (vcode 9 3) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨9, 0, .unit, (f (.add 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `modifyState` raises (variant `vcode 10 0`). -/
theorem modifyState_raises : ¬ mrSeqSpecV (vcode 10 0) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨10, 0, .unit, (f (.modAdd 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `modifyState` hangs (variant `vcode 10 1`). -/
theorem modifyState_hangs : ¬ mrSeqSpecV (vcode 10 1) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨10, 0, .unit, (f (.modAdd 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `modifyState` drops (variant `vcode 10 2`). -/
theorem modifyState_drops : ¬ mrSeqSpecV (vcode 10 2) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨10, 0, .unit, (f (.modAdd 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `modifyState` doubles (variant `vcode 10 3`). -/
theorem modifyState_doubles : ¬ mrSeqSpecV (vcode 10 3) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨10, 0, .unit, (f (.modAdd 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `tryModifyState` raises (variant `vcode 11 0`). -/
theorem tryModifyState_raises : ¬ mrSeqSpecV (vcode 11 0) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨11, 0, .unit, (f (.modAdd 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `tryModifyState` hangs (variant `vcode 11 1`). -/
theorem tryModifyState_hangs : ¬ mrSeqSpecV (vcode 11 1) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨11, 0, .unit, (f (.modAdd 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

end CatsEffectInLean.Proofs.Phase7.MapRefBatteryA
