import CatsEffectInLean.Proofs.Phase8.ACSeqStep

/-!
# `std.AtomicCell.seqSpec`: the segments of `ConcurrentImpl` (`k = 1`) (Phase 8 batch 8.4, track P3)

Each theorem is one segment of the run of `seqProg 1 fac (.nat a) ops`, for all `a`, `rest`,
`ds`, `out` (and the function id `f`, with the hypothesis `BH.ofId? f = some h`), proven by the
symbolic run `sym_run_ac`: from the boundary before an operation to the boundary after it. An
`eval*` segment with a behaviour that cedes `j + 1` times runs to the cede loop (`CF`), then
`cfLoop`, then the end of the behaviour.
-/

set_option Elab.async false

namespace CatsEffectInLean.Proofs.Phase8.ACSeq.K1

open CatsEffectInLean.Model CatsEffectInLean.Props.Phase7.AtomicCell
open CatsEffectInLean.Proofs.Phase8.SingleFiber CatsEffectInLean.Proofs.Phase8.ACSeq

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- The start: the factory `of` (`fac = 0`), then the script. -/
theorem initOf (a : Nat) (ops : List SOp) :
    RunF1 {} counterMaskModel envS (initFam counterMaskModel (seqProg 1 0 (.nat a) ops)) (bnd 1 a ops [] []) := by
  sym_run_ac 60

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- The start: the factory `empty` (`fac = 1`), then the script. -/
theorem initEmpty (a : Nat) (ops : List SOp) :
    RunF1 {} counterMaskModel envS (initFam counterMaskModel (seqProg 1 1 (.nat a) ops)) (bnd 1 a ops [] []) := by
  sym_run_ac 60

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- The end of the script: `get`, the root completes with `succeeded(a)`. -/
theorem endSeg (a : Nat) (ds : List DeferredCell) (out : List Val) :
    ∃ T, RunF1 {} counterMaskModel envS (bnd 1 a [] ds out) T ∧ ∀ rt g, EndDone a out (T rt g) := by
  refine ⟨?T, ?h, ?e⟩
  case h => sym_run_ac 60
  case e => intro _ _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- `get`. -/
theorem getSeg (a : Nat) (arg : Val) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel envS (bnd 1 a (⟨0, arg⟩ :: rest) ds out)
      (bnd 1 a rest ds (ansV (.right (.nat a)) :: out)) := by
  sym_run_ac 200

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- `set(n)`. -/
theorem setSeg (a n : Nat) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel envS (bnd 1 a (⟨1, .nat n⟩ :: rest) ds out)
      (bnd 1 n rest (ds ++ [{ value := none }]) (ansV (.right .unit) :: out)) := by
  sym_run_ac 200

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- `getAndSet(n)`. -/
theorem getAndSetSeg (a n : Nat) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel envS (bnd 1 a (⟨10, .nat n⟩ :: rest) ds out)
      (bnd 1 n rest (ds ++ [{ value := none }]) (ansV (.right (.nat a)) :: out)) := by
  sym_run_ac 200

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- `modify` with `a => (a + n, a)`. -/
theorem modSeg (a n f : Nat) (hf : BH.ofId? f = some (.modP n)) (hl : ¬ (Codec.isLibId f = true)) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel envS (bnd 1 a (⟨2, .fn f⟩ :: rest) ds out)
      (bnd 1 (a + n) rest (ds ++ [{ value := none }]) (ansV (.right (.nat a)) :: out)) := by
  sym_run_ac 200

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- Operation 4 with `a => a + n`. -/
theorem add4Seg (a n f : Nat) (hf : BH.ofId? f = some (.addP n)) (hl : ¬ (Codec.isLibId f = true)) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel envS (bnd 1 a (⟨4, .fn f⟩ :: rest) ds out)
      (bnd 1 (a + n) rest (ds ++ [{ value := none }]) (ansV (.right .unit) :: out)) := by
  sym_run_ac 200

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- Operation 6 with `a => a + n`. -/
theorem add6Seg (a n f : Nat) (hf : BH.ofId? f = some (.addP n)) (hl : ¬ (Codec.isLibId f = true)) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel envS (bnd 1 a (⟨6, .fn f⟩ :: rest) ds out)
      (bnd 1 (a + n) rest (ds ++ [{ value := none }]) (ansV (.right (.nat a)) :: out)) := by
  sym_run_ac 200

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- Operation 8 with `a => a + n`. -/
theorem add8Seg (a n f : Nat) (hf : BH.ofId? f = some (.addP n)) (hl : ¬ (Codec.isLibId f = true)) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel envS (bnd 1 a (⟨8, .fn f⟩ :: rest) ds out)
      (bnd 1 (a + n) rest (ds ++ [{ value := none }]) (ansV (.right (.nat (a + n))) :: out)) := by
  sym_run_ac 200

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- Operation 2 with a function that raises `bErr`. -/
theorem raise2Seg (a f : Nat) (hf : BH.ofId? f = some .raiseP) (hl : ¬ (Codec.isLibId f = true)) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel envS (bnd 1 a (⟨2, .fn f⟩ :: rest) ds out)
      (bnd 1 a rest (ds ++ [{ value := none }]) (ansV (.left (.err bErr)) :: out)) := by
  sym_run_ac 200

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- Operation 4 with a function that raises `bErr`. -/
theorem raise4Seg (a f : Nat) (hf : BH.ofId? f = some .raiseP) (hl : ¬ (Codec.isLibId f = true)) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel envS (bnd 1 a (⟨4, .fn f⟩ :: rest) ds out)
      (bnd 1 a rest (ds ++ [{ value := none }]) (ansV (.left (.err bErr)) :: out)) := by
  sym_run_ac 200

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- Operation 6 with a function that raises `bErr`. -/
theorem raise6Seg (a f : Nat) (hf : BH.ofId? f = some .raiseP) (hl : ¬ (Codec.isLibId f = true)) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel envS (bnd 1 a (⟨6, .fn f⟩ :: rest) ds out)
      (bnd 1 a rest (ds ++ [{ value := none }]) (ansV (.left (.err bErr)) :: out)) := by
  sym_run_ac 200

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- Operation 8 with a function that raises `bErr`. -/
theorem raise8Seg (a f : Nat) (hf : BH.ofId? f = some .raiseP) (hl : ¬ (Codec.isLibId f = true)) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel envS (bnd 1 a (⟨8, .fn f⟩ :: rest) ds out)
      (bnd 1 a rest (ds ++ [{ value := none }]) (ansV (.left (.err bErr)) :: out)) := by
  sym_run_ac 200

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- `evalModify` with a behaviour that succeeds with `(a + n, a)`. -/
theorem ev3ok (a n j f : Nat) (hf : BH.ofId? f = some (.effFn j n 1))
    (hl : ¬ (Codec.isLibId f = true)) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel envS (bnd 1 a (⟨3, .fn f⟩ :: rest) ds out)
      (bnd 1 (a + n) rest (ds ++ [{ value := none }]) (ansV (.right (.nat a)) :: markV :: out)) := by
  cases j with
  | zero => sym_run_ac 200
  | succ j =>
    rw [Nat.add_one] at hf
    refine RunF1.trans_runF (T := ?T) ?h1 ?h2
    case h1 => sym_run_ac_cede 200
    case h2 =>
      refine RunF.trans (cfLoop ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ n 1 (.nat a) j) ?h3
      sym_run_ac 200

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- Operation 3 with a behaviour that raises `bErr`. -/
theorem ev3err (a n j f : Nat) (hf : BH.ofId? f = some (.effFn j n 2))
    (hl : ¬ (Codec.isLibId f = true)) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel envS (bnd 1 a (⟨3, .fn f⟩ :: rest) ds out)
      (bnd 1 (a) rest (ds ++ [{ value := none }]) (ansV (.left (.err bErr)) :: markV :: out)) := by
  cases j with
  | zero => sym_run_ac 200
  | succ j =>
    rw [Nat.add_one] at hf
    refine RunF1.trans_runF (T := ?T) ?h1 ?h2
    case h1 => sym_run_ac_cede 200
    case h2 =>
      refine RunF.trans (cfLoop ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ n 2 (.nat a) j) ?h3
      sym_run_ac 200

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- Operation 5 with a behaviour that raises `bErr`. -/
theorem ev5err (a n j f : Nat) (hf : BH.ofId? f = some (.effFn j n 2))
    (hl : ¬ (Codec.isLibId f = true)) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel envS (bnd 1 a (⟨5, .fn f⟩ :: rest) ds out)
      (bnd 1 (a) rest (ds ++ [{ value := none }]) (ansV (.left (.err bErr)) :: markV :: out)) := by
  cases j with
  | zero => sym_run_ac 200
  | succ j =>
    rw [Nat.add_one] at hf
    refine RunF1.trans_runF (T := ?T) ?h1 ?h2
    case h1 => sym_run_ac_cede 200
    case h2 =>
      refine RunF.trans (cfLoop ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ n 2 (.nat a) j) ?h3
      sym_run_ac 200

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- Operation 7 with a behaviour that raises `bErr`. -/
theorem ev7err (a n j f : Nat) (hf : BH.ofId? f = some (.effFn j n 2))
    (hl : ¬ (Codec.isLibId f = true)) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel envS (bnd 1 a (⟨7, .fn f⟩ :: rest) ds out)
      (bnd 1 (a) rest (ds ++ [{ value := none }]) (ansV (.left (.err bErr)) :: markV :: out)) := by
  cases j with
  | zero => sym_run_ac 200
  | succ j =>
    rw [Nat.add_one] at hf
    refine RunF1.trans_runF (T := ?T) ?h1 ?h2
    case h1 => sym_run_ac_cede 200
    case h2 =>
      refine RunF.trans (cfLoop ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ n 2 (.nat a) j) ?h3
      sym_run_ac 200

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- Operation 9 with a behaviour that raises `bErr`. -/
theorem ev9err (a n j f : Nat) (hf : BH.ofId? f = some (.effFn j n 2))
    (hl : ¬ (Codec.isLibId f = true)) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel envS (bnd 1 a (⟨9, .fn f⟩ :: rest) ds out)
      (bnd 1 (a) rest (ds ++ [{ value := none }]) (ansV (.left (.err bErr)) :: markV :: out)) := by
  cases j with
  | zero => sym_run_ac 200
  | succ j =>
    rw [Nat.add_one] at hf
    refine RunF1.trans_runF (T := ?T) ?h1 ?h2
    case h1 => sym_run_ac_cede 200
    case h2 =>
      refine RunF.trans (cfLoop ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ n 2 (.nat a) j) ?h3
      sym_run_ac 200

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- Operation 5 with a behaviour that succeeds with `a + n`. -/
theorem ev5ok (a n j f : Nat) (hf : BH.ofId? f = some (.effFn j n 0))
    (hl : ¬ (Codec.isLibId f = true)) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel envS (bnd 1 a (⟨5, .fn f⟩ :: rest) ds out)
      (bnd 1 (a + n) rest (ds ++ [{ value := none }]) (ansV (.right .unit) :: markV :: out)) := by
  cases j with
  | zero => sym_run_ac 200
  | succ j =>
    rw [Nat.add_one] at hf
    refine RunF1.trans_runF (T := ?T) ?h1 ?h2
    case h1 => sym_run_ac_cede 200
    case h2 =>
      refine RunF.trans (cfLoop ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ n 0 (.nat a) j) ?h3
      sym_run_ac 200

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- Operation 7 with a behaviour that succeeds with `a + n`. -/
theorem ev7ok (a n j f : Nat) (hf : BH.ofId? f = some (.effFn j n 0))
    (hl : ¬ (Codec.isLibId f = true)) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel envS (bnd 1 a (⟨7, .fn f⟩ :: rest) ds out)
      (bnd 1 (a + n) rest (ds ++ [{ value := none }]) (ansV (.right (.nat a)) :: markV :: out)) := by
  cases j with
  | zero => sym_run_ac 200
  | succ j =>
    rw [Nat.add_one] at hf
    refine RunF1.trans_runF (T := ?T) ?h1 ?h2
    case h1 => sym_run_ac_cede 200
    case h2 =>
      refine RunF.trans (cfLoop ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ n 0 (.nat a) j) ?h3
      sym_run_ac 200

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- Operation 9 with a behaviour that succeeds with `a + n`. -/
theorem ev9ok (a n j f : Nat) (hf : BH.ofId? f = some (.effFn j n 0))
    (hl : ¬ (Codec.isLibId f = true)) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel envS (bnd 1 a (⟨9, .fn f⟩ :: rest) ds out)
      (bnd 1 (a + n) rest (ds ++ [{ value := none }]) (ansV (.right (.nat (a + n))) :: markV :: out)) := by
  cases j with
  | zero => sym_run_ac 200
  | succ j =>
    rw [Nat.add_one] at hf
    refine RunF1.trans_runF (T := ?T) ?h1 ?h2
    case h1 => sym_run_ac_cede 200
    case h2 =>
      refine RunF.trans (cfLoop ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ n 0 (.nat a) j) ?h3
      sym_run_ac 200

/-- The segments of implementation `1` (`ACSeqStep.Segs`). -/
theorem segs : Segs 1 where
  initOf := initOf
  initEmpty := initEmpty
  endSeg := endSeg
  getSeg := getSeg
  setSeg := setSeg
  getAndSetSeg := getAndSetSeg
  modSeg := modSeg
  add4Seg := add4Seg
  add6Seg := add6Seg
  add8Seg := add8Seg
  raiseSeg := by
    intro i hi
    simp only [Bool.or_eq_true, beq_iff_eq] at hi
    rcases hi with ((rfl | rfl) | rfl) | rfl
    · exact raise2Seg
    · exact raise4Seg
    · exact raise6Seg
    · exact raise8Seg
  evErr := by
    intro i hi
    simp only [Bool.or_eq_true, beq_iff_eq] at hi
    rcases hi with ((rfl | rfl) | rfl) | rfl
    · exact ev3err
    · exact ev5err
    · exact ev7err
    · exact ev9err
  ev3ok := ev3ok
  ev5ok := ev5ok
  ev7ok := ev7ok
  ev9ok := ev9ok

end CatsEffectInLean.Proofs.Phase8.ACSeq.K1
