import CatsEffectInLean.Proofs.Phase8.SymRun
import CatsEffectInLean.Proofs.Phase8.SingleFiber

/-!
# `std.Mutex.lock.seqSpec` (Phase 8 batch 8.3, track P2)

`mutexSeqSpec_proven : mutexSeqSpec` (`Props/Phase7/Semaphore.lean`, statement 10): for every
script of `lock` / `lockNested` ops, every observation of `mutexSeqRoot ops` over all preemptive
schedules (`outcomesP`) has the trace and the summary of `mutexSpec ops`.

The proof:

1. `SingleFiber.outcomes_of_good` (the single-fiber schedule lemma): the run has one fiber, so it
   is enough to follow the FIFO run in segments of families (`RunF1`).
2. The boundary families `bndF rest ds out`: the fiber is at the start of the rest `rest` of the
   script (`seqStepIO m rest`), with the `Deferred` table `ds` (one `WaitingCell` per lock, any
   length) and the trace `out`.
3. Four segments, each proven by the symbolic run `sym_run` for all `rest`, `ds`, `out`:
   `initSeg` (the start: `Mutex[IO]`, then the script), `lockSeg` (one `lock.use(_ => IO.unit)`:
   20 run-loop iterations, one new `Deferred`, one trace entry), `nestedSeg` (`lockNested`: the
   inner `lock` waits on the `Deferred` of the outer one; the fiber suspends and nothing else can
   run: `blocked`), `emptySeg` (the end of the script: `succeeded(())`).
4. The boundary predicate counts the leading `lock` ops (`B`); `mutexSpec` follows it.
-/

-- one theorem at a time: the segments in parallel need more than 10 GB, one by one about 2 GB
set_option Elab.async false

namespace CatsEffectInLean.Proofs.Phase8.MutexSeq

open CatsEffectInLean.Model CatsEffectInLean.Props.Phase7.Semaphore
open CatsEffectInLean.Proofs.Phase8.SingleFiber CatsEffectInLean.Proofs.Phase8.SeqEnv

/-- The fiber at a script boundary: no pending continuation but the run terminus, no finalizer,
no mask. -/
def bndFib (rt : ResumeTag) : Fiber CounterMask :=
  { id := 0, callbacks := [(0, .root)], resumeTag := rt, resumeIO := none, conts := [.runTerminusK], mask := {} }

/-- The boundary family: the rest `rest` of the script, the `Deferred` table `ds`, the trace
`out` (newest first). The mutex `Ref` (cell 0) holds `None` (the lock is free). -/
def bndF (rest : List SOp) (ds : List DeferredCell) (out : List Val) : Fam CounterMask :=
  fun rt g => ({ fib := bndFib rt, heap := { refs := [.none], out := out, deferreds := ds }, fibers := [g] },
    seqStepIO (Mutex.mutexId 0) rest)

/-- The environment of the segments. -/
abbrev envS : UserEnv := envOfG (Mutex.dispatch.go seqU)

/-- The trace entry of one `lock`. -/
abbrev ev : Val := .pair (.nat 7) .unit

/-- An end state where the fiber completed with `succeeded(())`, trace `out`. -/
def EndDone (out : List Val) (s : LState CounterMask) : Prop :=
  s.2 = .endFiber ∧ s.1.fib.id = 0 ∧ s.1.fibers.length = 1 ∧ s.1.heap.broken = none ∧
    s.1.fib.outcome = some (.succeeded .unit) ∧ s.1.heap.out = out

/-- An end state where the fiber waits and nothing else can run, trace `out`. -/
def EndBlocked (out : List Val) (s : LState CounterMask) : Prop :=
  s.2 = .endFiber ∧ s.1.fib.id = 0 ∧ s.1.fibers.length = 1 ∧ s.1.heap.broken = none ∧
    s.1.fib.outcome = none ∧ s.1.heap.ready = [] ∧ s.1.heap.timers = [] ∧ s.1.heap.out = out

/-! ## The segments -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem initSeg (ops : List SOp) :
    RunF1 {} counterMaskModel envS (initFam counterMaskModel (mutexSeqRoot ops)) (bndF ops [] []) := by
  sym_run 10

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem lockSeg (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel envS (bndF (.lock :: rest) ds out)
      (bndF rest (ds ++ [{ value := none }]) (ev :: out)) := by
  sym_run 30

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem emptySeg (ds : List DeferredCell) (out : List Val) :
    ∃ T, RunF1 {} counterMaskModel envS (bndF [] ds out) T ∧ ∀ rt g, EndDone out (T rt g) := by
  refine ⟨?T, ?h, ?e⟩
  case h => sym_run 10
  case e => intro _ _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem nestedSeg (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    ∃ T, RunF1 {} counterMaskModel envS (bndF (.lockNested :: rest) ds out) T ∧
      ∀ rt g, EndBlocked out (T rt g) := by
  refine ⟨?T, ?h, ?e⟩
  case h => sym_run 80
  case e => intro _ _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The specification side -/

theorem mutexSpec_replicate (k : Nat) (rest : List SOp) :
    mutexSpec (List.replicate k .lock ++ rest) =
      (List.replicate k ev ++ (mutexSpec rest).1, (mutexSpec rest).2) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, mutexSpec, ih]

theorem spec_done (k : Nat) : mutexSpec (List.replicate k .lock ++ []) = (List.replicate k ev, false) := by
  rw [mutexSpec_replicate]; simp [mutexSpec]

theorem spec_nested (k : Nat) (rest : List SOp) :
    mutexSpec (List.replicate k .lock ++ .lockNested :: rest) = (List.replicate k ev, true) := by
  rw [mutexSpec_replicate]; simp [mutexSpec]

/-- The property of an observation (the conclusion of `mutexSeqSpec`). -/
def Q (ops : List SOp) (o : Obs) : Prop :=
  o.out.reverse = (mutexSpec ops).1 ∧
    o.summary = (if (mutexSpec ops).2 then .blocked else .done (.succeeded .unit))

/-- The boundary families of the run of `ops`: after `k` leading `lock`s. -/
def B (ops : List SOp) (S : Fam CounterMask) : Prop :=
  ∃ k rest ds, ops = List.replicate k .lock ++ rest ∧ (∀ op ∈ rest, op = .lock ∨ op = .lockNested) ∧
    S = bndF rest ds (List.replicate k ev)

theorem runF_of_runF1 {S T : Fam CounterMask} (h : RunF1 {} counterMaskModel envS S T) :
    RunF {} counterMaskModel envS S T := by
  obtain ⟨S', hp, hs, hr⟩ := h
  exact RunF.step S S' T hp hs hr

theorem hB (ops : List SOp) :
    ∀ S, B ops S → Term (M := CounterMask) (Q ops) S ∨
      ∃ T, RunF1 {} counterMaskModel envS S T ∧ (B ops T ∨ Term (Q ops) T) := by
  rintro S ⟨k, rest, ds, hops, hrest, rfl⟩
  match rest, hrest with
  | [], _ =>
    obtain ⟨T, hr, he⟩ := emptySeg ds (List.replicate k ev)
    refine Or.inr ⟨T, hr, Or.inr fun rt g => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := he rt g
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [h5]
    refine ⟨?_, ?_⟩
    · rw [hops, spec_done]; simp [obsOf, h6]
    · rw [hops, spec_done]; rfl
  | .lock :: rest', hr =>
    refine Or.inr ⟨_, lockSeg rest' ds (List.replicate k ev), Or.inl ⟨k + 1, rest', ds ++ [{ value := none }], ?_, ?_, ?_⟩⟩
    · rw [hops, List.replicate_succ', List.append_assoc]; rfl
    · exact fun op h => hr op (List.mem_cons_of_mem _ h)
    · rw [List.replicate_succ]
  | .lockNested :: rest', _ =>
    obtain ⟨T, hr, he⟩ := nestedSeg rest' ds (List.replicate k ev)
    refine Or.inr ⟨T, hr, Or.inr fun rt g => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := he rt g
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [h5]
    refine ⟨h6, h7, ?_, ?_⟩
    · rw [hops, spec_nested]; simp [obsOf, h8]
    · rw [hops, spec_nested]; rfl
  | .acq _ :: _, hr => exact absurd (hr _ List.mem_cons_self) (by simp)
  | .rel _ :: _, hr => exact absurd (hr _ List.mem_cons_self) (by simp)
  | .tryAcq _ :: _, hr => exact absurd (hr _ List.mem_cons_self) (by simp)
  | .avail :: _, hr => exact absurd (hr _ List.mem_cons_self) (by simp)
  | .count :: _, hr => exact absurd (hr _ List.mem_cons_self) (by simp)
  | .permit :: _, hr => exact absurd (hr _ List.mem_cons_self) (by simp)

/-- **`std.Mutex.lock.seqSpec`**: proven. -/
theorem mutexSeqSpec_proven : mutexSeqSpec := by
  intro ops hops o ho
  rw [seqEnv_eq] at ho
  refine outcomes_of_good (B := B ops) (Q := Q ops) (hB ops) ?_ o ho
  exact ⟨_, runF_of_runF1 (initSeg ops), Or.inl ⟨0, ops, [], rfl, hops, rfl⟩⟩

end CatsEffectInLean.Proofs.Phase8.MutexSeq
