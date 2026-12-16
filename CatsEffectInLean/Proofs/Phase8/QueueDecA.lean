import CatsEffectInLean.Proofs.Phase8.QueueDec

/-!
# The `Async` queue-object decoder on object ids (Phase 8 batch 8.12, track Q7)

The `Async` twin of `QueueDec`. An `Async` queue object is the closure id
`QueueAsync.bObjId k cap b` (`BoundedAsyncQueue`, `DroppingAsyncQueue`: buffer cell `b`, takers
`b + 1`, offerers `b + 2`) or `QueueAsync.uObjId b` (`UnboundedAsyncQueue`: buffer `b`, takers
`b + 1`). The symbolic runs keep the id free, with three decoder equations as hypotheses: the
`Async` decoder gives the object, the `Concurrent` decoder gives `none`, and so
`QueueFactory.famOf` gives `async`. This module proves the three equations for the real ids, for
every kind, capacity and cell. No copy of a decoder.
-/

namespace CatsEffectInLean.Proofs.Phase8.QueueDecA

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Std

/-- The decoder equations of a free `BaseBoundedAsyncQueue` object id `o`. -/
def DecA (o : Nat) (k : QueueAsync.BKind) (cap b : Nat) : Prop :=
  QueueAsync.Obj.ofId? o = some (.bnd k cap b) ∧ QueueConcurrent.Obj.ofId? o = none ∧
    QueueFactory.famOf o = some .async

/-- The decoder equations of a free `UnboundedAsyncQueue` object id `o`. -/
def DecU (o : Nat) (b : Nat) : Prop :=
  QueueAsync.Obj.ofId? o = some (.unb b) ∧ QueueConcurrent.Obj.ofId? o = none ∧
    QueueFactory.famOf o = some .async

private theorem isLibId_lib (c : Val) : isLibId (2 * valToNat c + 1) = true := by
  simp [isLibId, Nat.add_mod]

theorem a_ofId_bObjId (k : QueueAsync.BKind) (cap b : Nat) :
    QueueAsync.Obj.ofId? (QueueAsync.bObjId k cap b) = some (.bnd k cap b) := by
  unfold QueueAsync.bObjId QueueAsync.Obj.ofId?
  rw [isLibId_lib]
  simp only [↓reduceIte]
  rw [WF.cloOfId_libFn, Option.bind_some, QueueAsync.bObjVal, ofCloVal_cloVal, QueueAsync.ns]
  cases k <;> simp [QueueAsync.BKind.code, QueueAsync.BKind.ofCode]

theorem c_ofId_bObjId (k : QueueAsync.BKind) (cap b : Nat) :
    QueueConcurrent.Obj.ofId? (QueueAsync.bObjId k cap b) = none := by
  unfold QueueAsync.bObjId QueueConcurrent.Obj.ofId?
  rw [isLibId_lib]
  simp only [↓reduceIte]
  rw [WF.cloOfId_libFn, Option.bind_some, QueueAsync.bObjVal, ofCloVal_cloVal, QueueAsync.ns]
  rfl

theorem a_ofId_uObjId (b : Nat) : QueueAsync.Obj.ofId? (QueueAsync.uObjId b) = some (.unb b) := by
  unfold QueueAsync.uObjId QueueAsync.Obj.ofId?
  rw [isLibId_lib]
  simp only [↓reduceIte]
  rw [WF.cloOfId_libFn, Option.bind_some, QueueAsync.uObjVal, ofCloVal_cloVal, QueueAsync.ns]
  simp

theorem c_ofId_uObjId (b : Nat) : QueueConcurrent.Obj.ofId? (QueueAsync.uObjId b) = none := by
  unfold QueueAsync.uObjId QueueConcurrent.Obj.ofId?
  rw [isLibId_lib]
  simp only [↓reduceIte]
  rw [WF.cloOfId_libFn, Option.bind_some, QueueAsync.uObjVal, ofCloVal_cloVal, QueueAsync.ns]
  rfl

/-- `famOf` from the two decoders on a free id. -/
theorem famOf_of_async {o : Nat} {x : QueueAsync.Obj} (ha : QueueAsync.Obj.ofId? o = some x)
    (hc : QueueConcurrent.Obj.ofId? o = none) : QueueFactory.famOf o = some .async := by
  unfold QueueFactory.famOf
  rw [hc, ha]
  rfl

/-- The real decoders meet `DecA` for every kind, capacity and buffer cell. -/
theorem decA_bObjId (k : QueueAsync.BKind) (cap b : Nat) : DecA (QueueAsync.bObjId k cap b) k cap b :=
  ⟨a_ofId_bObjId k cap b, c_ofId_bObjId k cap b, famOf_of_async (a_ofId_bObjId k cap b) (c_ofId_bObjId k cap b)⟩

/-- The real decoders meet `DecU` for every buffer cell. -/
theorem decU_uObjId (b : Nat) : DecU (QueueAsync.uObjId b) b :=
  ⟨a_ofId_uObjId b, c_ofId_uObjId b, famOf_of_async (a_ofId_uObjId b) (c_ofId_uObjId b)⟩

end CatsEffectInLean.Proofs.Phase8.QueueDecA
