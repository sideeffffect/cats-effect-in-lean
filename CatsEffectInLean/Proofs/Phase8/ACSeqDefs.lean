import CatsEffectInLean.Proofs.Phase8.SymRunAC
import CatsEffectInLean.Proofs.Phase8.SingleFiber

/-!
# `std.AtomicCell.seqSpec`: boundary families and the cede loop (Phase 8 batch 8.4, track P3)

The definitions of the proof of `acSeqSpec` (`Props/Phase7/AtomicCell.lean`, statement 1):

* `bnd k a rest ds out`: the boundary family of the run of `seqProg k fac (.nat a) ops`. The
  fiber is at the start of the rest `rest` of the script (`seqIO (cellK k) rest`); the cell holds
  `a`, the mutex is free; `ds` is the `Deferred` table (one cell per lock use) and `out` the trace
  (newest first). `AsyncImpl` (`k = 0`) has the mutex in `Ref` 0 and the value in `Ref` 1;
  `ConcurrentImpl` (`k = 1`) has the value in `Ref` 0 and the mutex in `Ref` 1.
* `CF L j n md x`: a state of a behaviour `effFn j' n md` with argument `x` at
  `IO.cede *> effStep j` (the cede loop); `L` holds the other fields of the state.
* `cfStep`: one turn of the cede loop (a `cede`, then the call of `effStep (j + 1)`), for every
  `L`, by `sym_run_ac`; `cfLoop`: the loop from `j` to `0`, by induction.
-/

set_option Elab.async false

namespace CatsEffectInLean.Proofs.Phase8.ACSeq

open CatsEffectInLean.Model CatsEffectInLean.Props.Phase7.AtomicCell
open CatsEffectInLean.Proofs.Phase8.SingleFiber CatsEffectInLean.Proofs.Phase8.SeqEnv

/-- The fiber at a script boundary: no pending continuation but the run terminus, no finalizer,
no mask. -/
def bndFib (rt : ResumeTag) : Fiber CounterMask :=
  { id := 0, callbacks := [(0, .root)], resumeTag := rt, resumeIO := none, conts := [.runTerminusK], mask := {} }

/-- The cell object of `seqProg k`: `AsyncImpl` (`k = 0`): mutex `Ref` 0, value `Ref` 1;
`ConcurrentImpl` (`k = 1`): value `Ref` 0, mutex `Ref` 1 (variant 0). -/
def cellK : Nat → Nat
  | 0 => (CatsEffectInLean.Std.AtomicCell.AL.obj 0 1 0 0).id
  | _ => (CatsEffectInLean.Std.AtomicCell.AL.obj 1 0 1 0).id

/-- The `Ref` table at a boundary: the cell holds `a`, the mutex is free. -/
def refsK : Nat → Nat → List Val
  | 0, a => [Mutex.emptyCell, .nat a]
  | _, a => [.nat a, Mutex.emptyCell]

/-- The boundary family. -/
def bnd (k a : Nat) (rest : List SOp) (ds : List DeferredCell) (out : List Val) : Fam CounterMask :=
  fun rt g => ({ fib := bndFib rt, heap := { refs := refsK k a, out := out, deferreds := ds }, fibers := [g] },
    seqIO (cellK k) rest)

/-- The environment of the segments. -/
abbrev envS : UserEnv := envOfG (CatsEffectInLean.Std.AtomicCell.dispatch.go behavedU)

theorem envB_eq : envB = envS := rfl

/-- An end state where the fiber completed with `succeeded(.nat a)`, trace `out`. -/
def EndDone (a : Nat) (out : List Val) (s : LState CounterMask) : Prop :=
  s.2 = .endFiber ∧ s.1.fib.id = 0 ∧ s.1.fibers.length = 1 ∧ s.1.heap.broken = none ∧
    s.1.fib.outcome = some (.succeeded (.nat a)) ∧ s.1.heap.out = out

/-- The fields of a state in the cede loop of a behaviour, except the term, the resume tag and
the fields that `chkRun` fixes. -/
structure LoopCtx where
  ls : Val
  cc : Nat
  os : List ObjEntry
  fins : List IO
  cbs : List (Nat × OutcomeCb)
  K : List ContK
  mask : CounterMask
  fz : Bool
  sp : Bool
  refs : List Val
  clock : Nat
  trace : List TraceEv
  hconts : List ContState
  handles : Nat
  out : List Val
  ds : List DeferredCell
  tc : Nat

/-- The state at `IO.cede *> effStep j` of a behaviour `effFn j' n md` with argument `x`. -/
def CF (L : LoopCtx) (j n md : Nat) (x : Val) : Fam CounterMask := fun rt g =>
  let fib : Fiber CounterMask := { id := 0, localState := L.ls, currentCtx := L.cc, objectState := L.os, finalizers := L.fins, callbacks := L.cbs, resumeTag := rt, resumeIO := none, conts := L.K, canceled := false, mask := L.mask, finalizing := L.fz, outcome := none, suspended := L.sp }
  let heap : Heap := { refs := L.refs, clock := L.clock, trace := L.trace, conts := L.hconts, ready := [], handles := L.handles, out := L.out, broken := none, deferreds := L.ds, timers := [], timerCount := L.tc }
  ({ fib := fib, heap := heap, fibers := [g] }, .flatMap .cede (BH.effStep j n md x).fn)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- One turn of the cede loop: `cede`, then `effStep (j + 1)` gives `cede *> effStep j`. (The
statement uses `Nat.succ j`: `j + 1` unfolds to `Nat.add` internals that the match of `BH.call`
on `j + 1` does not see.) -/
theorem cfStep (L : LoopCtx) (j n md : Nat) (x : Val) :
    RunF {} counterMaskModel envS (CF L (Nat.succ j) n md x) (CF L j n md x) := by
  sym_run_ac 10

/-- The cede loop from `j` to `0`. -/
theorem cfLoop (L : LoopCtx) (n md : Nat) (x : Val) :
    ∀ j, RunF {} counterMaskModel envS (CF L j n md x) (CF L 0 n md x)
  | 0 => RunF.refl _
  | j + 1 => RunF.trans (cfStep L j n md x) (cfLoop L n md x j)

end CatsEffectInLean.Proofs.Phase8.ACSeq
