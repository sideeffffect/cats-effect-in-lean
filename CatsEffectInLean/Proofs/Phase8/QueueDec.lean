import CatsEffectInLean.Std.QueueFactory
import CatsEffectInLean.Model.WellFormed

/-!
# The queue-object decoder on object ids (Phase 8 batch 8.7, track Q2)

A queue object is the closure id `QueueConcurrent.objId k cap s = 2 * valToNat (objVal k cap s) + 1`
(`Std/QueueConcurrent.lean`). With a free capacity `cap`, the kernel cannot evaluate
`Obj.ofId?` or `QueueFactory.famOf` on this id: it unfolds the pairing arithmetic of
`valToNat` and does not end (track Q continuation: 33 GB).

So the symbolic runs keep the object id abstract: a free id `o` with the two decoder equations
`Obj.ofId? o = some (.abs k cap s)` and `famOf o = some .abs` as hypotheses (the abstract
decoder `decQ`). `msym_run` rewrites each decoder call on `o` with them. This module proves
that the real decoder meets both equations for every `k`, `cap`, `s` (and the same for a
`Synchronous` object), so a theorem over the free id gives the theorem for the real object.
No copy of a decoder.
-/

namespace CatsEffectInLean.Proofs.Phase8.QueueDec

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Std

/-- The decoder equations of a free `AbstractQueue` object id `o` (kind `k`, capacity `cap`,
state cell `s`). -/
def DecQ (o : Nat) (k : QueueConcurrent.Kind) (cap s : Nat) : Prop :=
  QueueConcurrent.Obj.ofId? o = some (.abs k cap s) ∧ QueueFactory.famOf o = some .abs

/-- The decoder equations of a free `Synchronous` object id `o` (state cell `s`). -/
def DecS (o : Nat) (s : Nat) : Prop :=
  QueueConcurrent.Obj.ofId? o = some (.sync s) ∧ QueueFactory.famOf o = some .sync

private theorem isLibId_lib (c : Val) : isLibId (2 * valToNat c + 1) = true := by
  simp [isLibId, Nat.add_mod]

theorem obj_ofId_objId (k : QueueConcurrent.Kind) (cap s : Nat) :
    QueueConcurrent.Obj.ofId? (QueueConcurrent.objId k cap s) = some (.abs k cap s) := by
  unfold QueueConcurrent.objId QueueConcurrent.Obj.ofId?
  rw [isLibId_lib]
  simp only [↓reduceIte]
  rw [WF.cloOfId_libFn, Option.bind_some, QueueConcurrent.objVal, ofCloVal_cloVal, QueueConcurrent.ns]
  cases k <;> rfl

/-- `famOf` from `Obj.ofId?` on a free id (on the concrete id the kernel would unfold the
arithmetic of `valToNat`). -/
theorem famOf_of_abs {o : Nat} {k : QueueConcurrent.Kind} {cap s : Nat}
    (h : QueueConcurrent.Obj.ofId? o = some (.abs k cap s)) : QueueFactory.famOf o = some .abs := by
  unfold QueueFactory.famOf
  rw [h]

theorem famOf_of_sync {o s : Nat} (h : QueueConcurrent.Obj.ofId? o = some (.sync s)) :
    QueueFactory.famOf o = some .sync := by
  unfold QueueFactory.famOf
  rw [h]

theorem famOf_objId (k : QueueConcurrent.Kind) (cap s : Nat) :
    QueueFactory.famOf (QueueConcurrent.objId k cap s) = some .abs :=
  famOf_of_abs (obj_ofId_objId k cap s)

theorem obj_ofId_syncObjId (s : Nat) :
    QueueConcurrent.Obj.ofId? (QueueConcurrent.syncObjId s) = some (.sync s) := by
  unfold QueueConcurrent.syncObjId QueueConcurrent.Obj.ofId?
  rw [isLibId_lib]
  simp only [↓reduceIte]
  rw [WF.cloOfId_libFn, Option.bind_some, QueueConcurrent.syncObjVal, ofCloVal_cloVal,
    QueueConcurrent.ns]
  rfl

theorem famOf_syncObjId (s : Nat) :
    QueueFactory.famOf (QueueConcurrent.syncObjId s) = some .sync :=
  famOf_of_sync (obj_ofId_syncObjId s)

/-- The real decoder meets `DecQ` for every kind, capacity and state cell. -/
theorem decQ_objId (k : QueueConcurrent.Kind) (cap s : Nat) :
    DecQ (QueueConcurrent.objId k cap s) k cap s :=
  ⟨obj_ofId_objId k cap s, famOf_objId k cap s⟩

/-- The real decoder meets `DecS` for every state cell. -/
theorem decS_syncObjId (s : Nat) : DecS (QueueConcurrent.syncObjId s) s :=
  ⟨obj_ofId_syncObjId s, famOf_syncObjId s⟩

end CatsEffectInLean.Proofs.Phase8.QueueDec
