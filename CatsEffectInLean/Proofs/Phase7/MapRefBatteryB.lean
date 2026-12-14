import CatsEffectInLean.Proofs.Phase7.MapRefDefs

/-!
# `MapRef` decision 63 battery, part B (Phase 7, track M)

Each theorem: the mirror variant (`Std/MapRef.lean`, `vcode i w`: operation `i`, wrong kind `w` =
raises, hangs, drops, doubles; factories `i = 17 + f`: raises, hangs; `151`: the `access` setter
ignores the snapshot; `oneSided + x`: `x` on kinds ≠ 0 only) breaks `mrSeqSpec` on one script
(`ofConcurrentHashMap` unless named; key 0 set to `Some 5` first), kernel-checked (`decide +kernel`,
fuel 300, FIFO schedule). The table is in `Proofs/Phase7/MapRefWitness.lean`. Kernel runs: in
lean_lib `HeavyProofs` (decision 69; not the default build).
-/

namespace CatsEffectInLean.Proofs.Phase7.MapRefBatteryB

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.MapRef
open CatsEffectInLean.Proofs.Phase7.MapRefDefs
open CatsEffectInLean.Std.MapRef (vcode oneSided)

/-- A behaviour as a function value. -/
def f (b : BH) : Val := b.fn

set_option maxRecDepth 100000 in
/-- `tryModifyState` drops (variant `vcode 11 2`). -/
theorem tryModifyState_drops : ¬ mrSeqSpecV (vcode 11 2) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨11, 0, .unit, (f (.modAdd 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `tryModifyState` doubles (variant `vcode 11 3`). -/
theorem tryModifyState_doubles : ¬ mrSeqSpecV (vcode 11 3) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨11, 0, .unit, (f (.modAdd 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `unsetKey` raises (variant `vcode 12 0`). -/
theorem unsetKey_raises : ¬ mrSeqSpecV (vcode 12 0) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨12, 0, .unit, .unit⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `unsetKey` hangs (variant `vcode 12 1`). -/
theorem unsetKey_hangs : ¬ mrSeqSpecV (vcode 12 1) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨12, 0, .unit, .unit⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `unsetKey` drops (variant `vcode 12 2`). -/
theorem unsetKey_drops : ¬ mrSeqSpecV (vcode 12 2) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨12, 0, .unit, .unit⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `setKeyValue` raises (variant `vcode 13 0`). -/
theorem setKeyValue_raises : ¬ mrSeqSpecV (vcode 13 0) :=
  breaks_of_seqBad _ 0 1 [] [⟨1, 0, .unit, (.some (.nat 5))⟩, ⟨13, 0, .unit, (.nat 8)⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `setKeyValue` hangs (variant `vcode 13 1`). -/
theorem setKeyValue_hangs : ¬ mrSeqSpecV (vcode 13 1) :=
  breaks_of_seqBad _ 0 1 [] [⟨1, 0, .unit, (.some (.nat 5))⟩, ⟨13, 0, .unit, (.nat 8)⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `setKeyValue` drops (variant `vcode 13 2`). -/
theorem setKeyValue_drops : ¬ mrSeqSpecV (vcode 13 2) :=
  breaks_of_seqBad _ 0 1 [] [⟨1, 0, .unit, (.some (.nat 5))⟩, ⟨13, 0, .unit, (.nat 8)⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `getAndSetKeyValue` raises (variant `vcode 14 0`). -/
theorem getAndSetKeyValue_raises : ¬ mrSeqSpecV (vcode 14 0) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨14, 0, .unit, (.nat 9)⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `getAndSetKeyValue` hangs (variant `vcode 14 1`). -/
theorem getAndSetKeyValue_hangs : ¬ mrSeqSpecV (vcode 14 1) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨14, 0, .unit, (.nat 9)⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `getAndSetKeyValue` drops (variant `vcode 14 2`). -/
theorem getAndSetKeyValue_drops : ¬ mrSeqSpecV (vcode 14 2) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨14, 0, .unit, (.nat 9)⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `getAndSetKeyValue` doubles (variant `vcode 14 3`). -/
theorem getAndSetKeyValue_doubles : ¬ mrSeqSpecV (vcode 14 3) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨14, 0, .unit, (.nat 9)⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `updateKeyValueIfSet` raises (variant `vcode 15 0`). -/
theorem updateKeyValueIfSet_raises : ¬ mrSeqSpecV (vcode 15 0) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨15, 0, .unit, (f (.add 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `updateKeyValueIfSet` hangs (variant `vcode 15 1`). -/
theorem updateKeyValueIfSet_hangs : ¬ mrSeqSpecV (vcode 15 1) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨15, 0, .unit, (f (.add 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `updateKeyValueIfSet` drops (variant `vcode 15 2`). -/
theorem updateKeyValueIfSet_drops : ¬ mrSeqSpecV (vcode 15 2) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨15, 0, .unit, (f (.add 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `updateKeyValueIfSet` doubles (variant `vcode 15 3`). -/
theorem updateKeyValueIfSet_doubles : ¬ mrSeqSpecV (vcode 15 3) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨15, 0, .unit, (f (.add 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `modifyKeyValueIfSet` raises (variant `vcode 16 0`). -/
theorem modifyKeyValueIfSet_raises : ¬ mrSeqSpecV (vcode 16 0) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨16, 0, .unit, (f (.modAdd 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `modifyKeyValueIfSet` hangs (variant `vcode 16 1`). -/
theorem modifyKeyValueIfSet_hangs : ¬ mrSeqSpecV (vcode 16 1) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨16, 0, .unit, (f (.modAdd 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `modifyKeyValueIfSet` drops (variant `vcode 16 2`). -/
theorem modifyKeyValueIfSet_drops : ¬ mrSeqSpecV (vcode 16 2) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨16, 0, .unit, (f (.modAdd 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `modifyKeyValueIfSet` doubles (variant `vcode 16 3`). -/
theorem modifyKeyValueIfSet_doubles : ¬ mrSeqSpecV (vcode 16 3) :=
  breaks_of_seqBad _ 0 1 [] [⟨13, 0, .unit, .nat 5⟩, ⟨16, 0, .unit, (f (.modAdd 1))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `ofConcurrentHashMap` raises (variant `vcode 17 0`). -/
theorem ofConcurrentHashMap_raises : ¬ mrSeqSpecV (vcode 17 0) :=
  breaks_of_seqBad _ 0 1 [] [⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `ofConcurrentHashMap` hangs (variant `vcode 17 1`). -/
theorem ofConcurrentHashMap_hangs : ¬ mrSeqSpecV (vcode 17 1) :=
  breaks_of_seqBad _ 0 1 [] [⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `inConcurrentHashMap` raises (variant `vcode 18 0`). -/
theorem inConcurrentHashMap_raises : ¬ mrSeqSpecV (vcode 18 0) :=
  breaks_of_seqBad _ 1 1 [] [⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `inConcurrentHashMap` hangs (variant `vcode 18 1`). -/
theorem inConcurrentHashMap_hangs : ¬ mrSeqSpecV (vcode 18 1) :=
  breaks_of_seqBad _ 1 1 [] [⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `apply` raises (variant `vcode 19 0`). -/
theorem apply_raises : ¬ mrSeqSpecV (vcode 19 0) :=
  breaks_of_seqBad _ 2 1 [] [⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `apply` hangs (variant `vcode 19 1`). -/
theorem apply_hangs : ¬ mrSeqSpecV (vcode 19 1) :=
  breaks_of_seqBad _ 2 1 [] [⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `ofScalaConcurrentTrieMap` raises (variant `vcode 20 0`). -/
theorem ofScalaConcurrentTrieMap_raises : ¬ mrSeqSpecV (vcode 20 0) :=
  breaks_of_seqBad _ 3 1 [] [⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `ofScalaConcurrentTrieMap` hangs (variant `vcode 20 1`). -/
theorem ofScalaConcurrentTrieMap_hangs : ¬ mrSeqSpecV (vcode 20 1) :=
  breaks_of_seqBad _ 3 1 [] [⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `inScalaConcurrentTrieMap` raises (variant `vcode 21 0`). -/
theorem inScalaConcurrentTrieMap_raises : ¬ mrSeqSpecV (vcode 21 0) :=
  breaks_of_seqBad _ 4 1 [] [⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `inScalaConcurrentTrieMap` hangs (variant `vcode 21 1`). -/
theorem inScalaConcurrentTrieMap_hangs : ¬ mrSeqSpecV (vcode 21 1) :=
  breaks_of_seqBad _ 4 1 [] [⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `ofSingleImmutableMap` raises (variant `vcode 22 0`). -/
theorem ofSingleImmutableMap_raises : ¬ mrSeqSpecV (vcode 22 0) :=
  breaks_of_seqBad _ 5 1 [] [⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `ofSingleImmutableMap` hangs (variant `vcode 22 1`). -/
theorem ofSingleImmutableMap_hangs : ¬ mrSeqSpecV (vcode 22 1) :=
  breaks_of_seqBad _ 5 1 [] [⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `inSingleImmutableMap` raises (variant `vcode 23 0`). -/
theorem inSingleImmutableMap_raises : ¬ mrSeqSpecV (vcode 23 0) :=
  breaks_of_seqBad _ 6 1 [] [⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `inSingleImmutableMap` hangs (variant `vcode 23 1`). -/
theorem inSingleImmutableMap_hangs : ¬ mrSeqSpecV (vcode 23 1) :=
  breaks_of_seqBad _ 6 1 [] [⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `ofShardedImmutableMap` raises (variant `vcode 24 0`). -/
theorem ofShardedImmutableMap_raises : ¬ mrSeqSpecV (vcode 24 0) :=
  breaks_of_seqBad _ 7 1 [] [⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `ofShardedImmutableMap` hangs (variant `vcode 24 1`). -/
theorem ofShardedImmutableMap_hangs : ¬ mrSeqSpecV (vcode 24 1) :=
  breaks_of_seqBad _ 7 1 [] [⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `inShardedImmutableMap` raises (variant `vcode 25 0`). -/
theorem inShardedImmutableMap_raises : ¬ mrSeqSpecV (vcode 25 0) :=
  breaks_of_seqBad _ 8 1 [] [⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `inShardedImmutableMap` hangs (variant `vcode 25 1`). -/
theorem inShardedImmutableMap_hangs : ¬ mrSeqSpecV (vcode 25 1) :=
  breaks_of_seqBad _ 8 1 [] [⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The `access` setter writes and returns `true` after a change (variant 151). -/
theorem setter_ignores_snapshot : ¬ mrSeqSpecV (151) :=
  breaks_of_seqBad _ 0 1 [] [⟨7, 0, .unit, .pair (.some (.nat 7)) (.some (.pair (.nat 0) (.some (.nat 9))))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- The same on `ofSingleImmutableMap` (variant 151). -/
theorem setter_ignores_snapshot_single : ¬ mrSeqSpecV (151) :=
  breaks_of_seqBad _ 5 1 [] [⟨7, 0, .unit, .pair (.some (.nat 7)) (.some (.pair (.nat 0) (.some (.nat 9))))⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `get` drops on kinds ≠ 0 only (`oneSided + vcode 0 2`), `ofScalaConcurrentTrieMap`. -/
theorem oneSided_get_drops_ofScalaConcurrentTrieMap : ¬ mrSeqSpecV (oneSided + vcode 0 2) :=
  breaks_of_seqBad _ 3 2 [] [⟨13, 0, .unit, .nat 5⟩, ⟨0, 0, .unit, .unit⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `get` drops on kinds ≠ 0 only (`oneSided + vcode 0 2`), `ofSingleImmutableMap`. -/
theorem oneSided_get_drops_ofSingleImmutableMap : ¬ mrSeqSpecV (oneSided + vcode 0 2) :=
  breaks_of_seqBad _ 5 2 [] [⟨13, 0, .unit, .nat 5⟩, ⟨0, 0, .unit, .unit⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 100000 in
/-- `get` drops on kinds ≠ 0 only (`oneSided + vcode 0 2`), `ofShardedImmutableMap`. -/
theorem oneSided_get_drops_ofShardedImmutableMap : ¬ mrSeqSpecV (oneSided + vcode 0 2) :=
  breaks_of_seqBad _ 7 2 [] [⟨13, 0, .unit, .nat 5⟩, ⟨0, 0, .unit, .unit⟩, ⟨0, 0, .unit, .unit⟩] 300 (by decide) (by decide) (by decide +kernel)

end CatsEffectInLean.Proofs.Phase7.MapRefBatteryB
