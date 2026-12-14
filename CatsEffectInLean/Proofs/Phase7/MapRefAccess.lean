import CatsEffectInLean.Proofs.Phase7.MapRefDefs

/-!
# `MapRef.access` across keys: refutation of `mrAccessKeyIndep` (Phase 7, track M; bug CE-0130)

`ofSingleImmutableMap` (factory 5), empty map: `access(0)` takes the snapshot `None`, then
`setKeyValue`-like `set(Some 1)` on key 1, then the setter `Some 42` of key 0. The contents of key 0
did not change, so `K/Ref.scala:67-77` promises `true` and key 0 = `Some 42`. The lens setter
(`K/Ref.scala:454-458`) runs `SyncRef`'s `compareAndSet` on the whole map (`SyncRef.scala:47-52`),
the map object changed, so it returns `false` and writes nothing. Kernel-checked
(`decide +kernel`, fuel 200, FIFO schedule). Same run with `ofConcurrentHashMap` (factory 0):
the specification holds (`chm_meets`).
-/

namespace CatsEffectInLean.Proofs.Phase7.MapRefAccess

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.MapRef
open CatsEffectInLean.Proofs.Phase7.MapRefDefs

/-- `access(0)`; `set(Some 1)` on key 1; setter `Some 42`; then `get` of keys 0 and 1. -/
def cross : List SOp :=
  [⟨7, 0, .unit, .pair (.some (.nat 42)) (.some (.pair (.nat 1) (.some (.nat 1))))⟩,
   ⟨0, 0, .unit, .unit⟩, ⟨0, 1, .unit, .unit⟩]

set_option maxRecDepth 100000 in
/-- `ofSingleImmutableMap`: the setter returns `false`, key 0 stays `None`. -/
theorem single_breaks : seqBad 0 5 1 [] cross 200 = true := by decide +kernel

/-- Statement 2 is false: refuted by `ofSingleImmutableMap` (bug CE-0130). -/
theorem mrAccessKeyIndep_refuted : ¬ mrAccessKeyIndep :=
  breaks2_of_seqBad 0 5 1 [] cross 200 (by decide) single_breaks

set_option maxRecDepth 100000 in
/-- The same script with `ofConcurrentHashMap` meets the specification (the twins disagree). -/
theorem chm_meets : seqGood 0 0 1 [] cross 200 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- `ofShardedImmutableMap` with one shard: also `false`. -/
theorem sharded1_breaks : seqBad 0 7 1 [] cross 200 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- `ofShardedImmutableMap` with two shards: keys 0 and 1 are in different shards, the setter
returns `true` (ordinary inputs: the bug needs two keys in one shard). -/
theorem sharded2_meets : seqGood 0 7 2 [] cross 200 = true := by decide +kernel

end CatsEffectInLean.Proofs.Phase7.MapRefAccess
