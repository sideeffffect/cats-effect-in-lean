import CatsEffectInLean.Proofs.Phase8.SymRun
import CatsEffectInLean.Proofs.Phase8.SingleFiber

/-!
# `std.Semaphore.seqSpec` (Phase 8 batch 8.3, track P2)

`semSeqSpec_proven : semSeqSpec` (`Props/Phase7/Semaphore.lean`, statement 9): for every permit
count `k` and every script of `acquireN`, `releaseN`, `tryAcquireN`, `available`, `count`,
`permit.use(_ => available)`, every observation of `semSeqRoot k ops` over all preemptive
schedules (`outcomesP`) has the trace and the summary of `semSpec k ops`.

The proof has the shape of `MutexSeq.mutexSeqSpec_proven`:

1. `SingleFiber.outcomes_of_good`: one fiber, so it is enough to follow the run in segments.
2. The boundary families `bndS p rest ds out`: the fiber is at the start of the rest `rest`, the
   semaphore `Ref` (cell 0) holds `State(p, Q())` (no waiter: one fiber that waits never
   continues), the `Deferred` table is `ds`, the trace is `out`.
3. One segment per op and branch, each proven by `sym_run` for all `p`, `rest`, `ds`, `out` (and
   the op argument `m + 1`). A branch of the model (`n ≤ permits`) is decided by the hypothesis of
   the segment (`sym_run` rewrites the `Decidable` instance with it). `acquireN`/`permit` without
   enough permits: the fiber waits on its gate and nothing else can run (`blocked`).
4. The boundary predicate `B` relates the trace to `semSpec`.
-/

-- one theorem at a time (memory)
set_option Elab.async false

namespace CatsEffectInLean.Proofs.Phase8.SemSeq

open CatsEffectInLean.Model CatsEffectInLean.Props.Phase7.Semaphore
open CatsEffectInLean.Proofs.Phase8.SingleFiber CatsEffectInLean.Proofs.Phase8.SeqEnv

/-- The fiber at a script boundary. -/
def bndFib (rt : ResumeTag) : Fiber CounterMask :=
  { id := 0, callbacks := [(0, .root)], resumeTag := rt, resumeIO := none, conts := [.runTerminusK], mask := {} }

/-- The boundary family: `p` permits and no waiter, the rest `rest` of the script, the `Deferred`
table `ds`, the trace `out` (newest first). -/
def bndS (p : Nat) (rest : List SOp) (ds : List DeferredCell) (out : List Val) : Fam CounterMask :=
  fun rt g => ({ fib := bndFib rt, heap := { refs := [Model.Semaphore.stateV p []], out := out, deferreds := ds }, fibers := [g] },
    seqStepIO (Model.Semaphore.semId 0) rest)

/-- The trace entry of an op with tag `t` and answer `x`. -/
abbrev ev (t : Nat) (x : Val) : Val := .pair (.nat t) x

/-- An end state where the fiber completed with `succeeded(())`, trace `out`. -/
def EndDone (out : List Val) (s : LState CounterMask) : Prop :=
  s.2 = .endFiber ∧ s.1.fib.id = 0 ∧ s.1.fibers.length = 1 ∧ s.1.heap.broken = none ∧
    s.1.fib.outcome = some (.succeeded .unit) ∧ s.1.heap.out = out

/-- An end state where the fiber waits and nothing else can run, trace `out`. -/
def EndBlocked (out : List Val) (s : LState CounterMask) : Prop :=
  s.2 = .endFiber ∧ s.1.fib.id = 0 ∧ s.1.fibers.length = 1 ∧ s.1.heap.broken = none ∧
    s.1.fib.outcome = none ∧ s.1.heap.ready = [] ∧ s.1.heap.timers = [] ∧ s.1.heap.out = out

/-! ## The segments -/

set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem initSeg (k : Nat) (ops : List SOp) :
    RunF1 {} counterMaskModel (envOfG (Mutex.dispatch.go seqU))
      (initFam counterMaskModel (semSeqRoot k ops)) (bndS k ops [] []) := by
  sym_run 10

theorem emptySeg (p : Nat) (ds : List DeferredCell) (out : List Val) :
    ∃ T, RunF1 {} counterMaskModel (envOfG (Mutex.dispatch.go seqU)) (bndS p [] ds out) T ∧
      ∀ rt g, EndDone out (T rt g) := by
  refine ⟨?T, ?h, ?e⟩
  case h => sym_run 10
  case e => intro _ _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem acq0Seg (p : Nat) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel (envOfG (Mutex.dispatch.go seqU)) (bndS p (.acq 0 :: rest) ds out)
      (bndS p rest ds (ev 1 .unit :: out)) := by
  sym_run 30

theorem acqLeSeg (p m : Nat) (rest : List SOp) (ds : List DeferredCell) (out : List Val) (_h : m + 1 ≤ p) :
    RunF1 {} counterMaskModel (envOfG (Mutex.dispatch.go seqU)) (bndS p (.acq (m + 1) :: rest) ds out)
      (bndS (p - (m + 1)) rest (ds ++ [{ value := none }]) (ev 1 .unit :: out)) := by
  sym_run 60

theorem acqGtSeg (p m : Nat) (rest : List SOp) (ds : List DeferredCell) (out : List Val) (_h : ¬ m + 1 ≤ p) :
    ∃ T, RunF1 {} counterMaskModel (envOfG (Mutex.dispatch.go seqU)) (bndS p (.acq (m + 1) :: rest) ds out) T ∧
      ∀ rt g, EndBlocked out (T rt g) := by
  refine ⟨?T, ?h, ?e⟩
  case h => sym_run 60
  case e => intro _ _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rel0Seg (p : Nat) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel (envOfG (Mutex.dispatch.go seqU)) (bndS p (.rel 0 :: rest) ds out)
      (bndS p rest ds (ev 2 .unit :: out)) := by
  sym_run 30

theorem relSeg (p m : Nat) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel (envOfG (Mutex.dispatch.go seqU)) (bndS p (.rel (m + 1) :: rest) ds out)
      (bndS (p + (m + 1)) rest ds (ev 2 .unit :: out)) := by
  sym_run 60

theorem try0Seg (p : Nat) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel (envOfG (Mutex.dispatch.go seqU)) (bndS p (.tryAcq 0 :: rest) ds out)
      (bndS p rest ds (ev 3 (.bool true) :: out)) := by
  sym_run 30

theorem tryLeSeg (p m : Nat) (rest : List SOp) (ds : List DeferredCell) (out : List Val) (_h : m + 1 ≤ p) :
    RunF1 {} counterMaskModel (envOfG (Mutex.dispatch.go seqU)) (bndS p (.tryAcq (m + 1) :: rest) ds out)
      (bndS (p - (m + 1)) rest ds (ev 3 (.bool true) :: out)) := by
  sym_run 30

theorem tryGtSeg (p m : Nat) (rest : List SOp) (ds : List DeferredCell) (out : List Val) (_h : ¬ m + 1 ≤ p) :
    RunF1 {} counterMaskModel (envOfG (Mutex.dispatch.go seqU)) (bndS p (.tryAcq (m + 1) :: rest) ds out)
      (bndS p rest ds (ev 3 (.bool false) :: out)) := by
  sym_run 30

theorem availSeg (p : Nat) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel (envOfG (Mutex.dispatch.go seqU)) (bndS p (.avail :: rest) ds out)
      (bndS p rest ds (ev 4 (.nat p) :: out)) := by
  sym_run 30

theorem countSeg (p : Nat) (rest : List SOp) (ds : List DeferredCell) (out : List Val) :
    RunF1 {} counterMaskModel (envOfG (Mutex.dispatch.go seqU)) (bndS p (.count :: rest) ds out)
      (bndS p rest ds (ev 5 (.int p) :: out)) := by
  sym_run 30

theorem permitOkSeg (p : Nat) (rest : List SOp) (ds : List DeferredCell) (out : List Val) (_h : 1 ≤ p) :
    RunF1 {} counterMaskModel (envOfG (Mutex.dispatch.go seqU)) (bndS p (.permit :: rest) ds out)
      (bndS (p - 1 + 1) rest (ds ++ [{ value := none }]) (ev 6 (.nat (p - 1)) :: out)) := by
  sym_run 150

theorem permitBlkSeg (p : Nat) (rest : List SOp) (ds : List DeferredCell) (out : List Val) (_h : ¬ 1 ≤ p) :
    ∃ T, RunF1 {} counterMaskModel (envOfG (Mutex.dispatch.go seqU)) (bndS p (.permit :: rest) ds out) T ∧
      ∀ rt g, EndBlocked out (T rt g) := by
  refine ⟨?T, ?h, ?e⟩
  case h => sym_run 150
  case e => intro _ _; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The specification side -/

/-- The property of an observation (the conclusion of `semSeqSpec`). -/
def Q (k : Nat) (ops : List SOp) (o : Obs) : Prop :=
  o.out.reverse = (semSpec k ops).1 ∧
    o.summary = (if (semSpec k ops).2 then .blocked else .done (.succeeded .unit))

/-- The ops of the statement. -/
def Ok (rest : List SOp) : Prop := ∀ op ∈ rest, op ≠ .lock ∧ op ≠ .lockNested

/-- The boundary families of the run of `ops` on `Semaphore(k)`: the trace so far and the
specification of the rest make the specification of `ops`. -/
def B (k : Nat) (ops : List SOp) (S : Fam CounterMask) : Prop :=
  ∃ p rest ds out, Ok rest ∧
    semSpec k ops = (out.reverse ++ (semSpec p rest).1, (semSpec p rest).2) ∧ S = bndS p rest ds out

theorem runF_of_runF1 {S T : Fam CounterMask}
    (h : RunF1 {} counterMaskModel (envOfG (Mutex.dispatch.go seqU)) S T) :
    RunF {} counterMaskModel (envOfG (Mutex.dispatch.go seqU)) S T := by
  obtain ⟨S', hp, hs, hr⟩ := h
  exact RunF.step S S' T hp hs hr

/-- One recorded answer `x`, then the rest `rest'` from `p'` permits. -/
theorem spec_next {k : Nat} {ops : List SOp} {p p' : Nat} {rest rest' : List SOp} {out : List Val} (x : Val)
    (h : semSpec k ops = (out.reverse ++ (semSpec p rest).1, (semSpec p rest).2))
    (hs : semSpec p rest = (x :: (semSpec p' rest').1, (semSpec p' rest').2)) :
    semSpec k ops = ((x :: out).reverse ++ (semSpec p' rest').1, (semSpec p' rest').2) := by
  rw [h, hs]; simp

/-- A boundary step: the next boundary family. -/
theorem nextB {k : Nat} {ops : List SOp} {p p' : Nat} {rest rest' : List SOp} {ds ds' : List DeferredCell}
    {out : List Val} (x : Val) (hok : Ok rest')
    (h : semSpec k ops = (out.reverse ++ (semSpec p rest).1, (semSpec p rest).2))
    (hs : semSpec p rest = (x :: (semSpec p' rest').1, (semSpec p' rest').2))
    (hr : RunF1 {} counterMaskModel (envOfG (Mutex.dispatch.go seqU)) (bndS p rest ds out) (bndS p' rest' ds' (x :: out))) :
    ∃ T, RunF1 {} counterMaskModel (envOfG (Mutex.dispatch.go seqU)) (bndS p rest ds out) T ∧
      (B k ops T ∨ Term (Q k ops) T) :=
  ⟨_, hr, Or.inl ⟨p', rest', ds', x :: out, hok, spec_next x h hs, rfl⟩⟩

/-- A blocking segment: an end family. -/
theorem blockedB {k : Nat} {ops : List SOp} {p : Nat} {rest : List SOp} {ds : List DeferredCell} {out : List Val}
    (h : semSpec k ops = (out.reverse ++ (semSpec p rest).1, (semSpec p rest).2))
    (hs : semSpec p rest = ([], true))
    (hseg : ∃ T, RunF1 {} counterMaskModel (envOfG (Mutex.dispatch.go seqU)) (bndS p rest ds out) T ∧
      ∀ rt g, EndBlocked out (T rt g)) :
    ∃ T, RunF1 {} counterMaskModel (envOfG (Mutex.dispatch.go seqU)) (bndS p rest ds out) T ∧
      (B k ops T ∨ Term (Q k ops) T) := by
  obtain ⟨T, hr, he⟩ := hseg
  refine ⟨T, hr, Or.inr fun rt g => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := he rt g
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [h5]
  refine ⟨h6, h7, ?_, ?_⟩
  · simp [obsOf, h8, h, hs]
  · simp [obsOf, h, hs]

theorem hB (k : Nat) (ops : List SOp) :
    ∀ S, B k ops S → Term (M := CounterMask) (Q k ops) S ∨
      ∃ T, RunF1 {} counterMaskModel (envOfG (Mutex.dispatch.go seqU)) S T ∧ (B k ops T ∨ Term (Q k ops) T) := by
  rintro S ⟨p, rest, ds, out, hok, h, rfl⟩
  right
  match rest, hok with
  | [], _ =>
    obtain ⟨T, hr, he⟩ := emptySeg p ds out
    refine ⟨T, hr, Or.inr fun rt g => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := he rt g
    refine ⟨h1, h2, h3, h4, ?_⟩
    rw [h5]
    refine ⟨?_, ?_⟩
    · simp [obsOf, h6, h, semSpec]
    · simp [obsOf, h, semSpec]
  | .acq 0 :: rest', hok =>
    exact nextB _ (fun op hm => hok op (List.mem_cons_of_mem _ hm)) h (by simp [semSpec, SOp.tag]) (acq0Seg p rest' ds out)
  | .acq (m + 1) :: rest', hok =>
    by_cases hp : m + 1 ≤ p
    · exact nextB _ (fun op hm => hok op (List.mem_cons_of_mem _ hm)) h (by simp [semSpec, SOp.tag, hp])
        (acqLeSeg p m rest' ds out hp)
    · exact blockedB h (by simp [semSpec, hp]) (acqGtSeg p m rest' ds out hp)
  | .rel 0 :: rest', hok =>
    exact nextB _ (fun op hm => hok op (List.mem_cons_of_mem _ hm)) h (by simp [semSpec, SOp.tag]) (rel0Seg p rest' ds out)
  | .rel (m + 1) :: rest', hok =>
    exact nextB _ (fun op hm => hok op (List.mem_cons_of_mem _ hm)) h (by simp [semSpec, SOp.tag]) (relSeg p m rest' ds out)
  | .tryAcq 0 :: rest', hok =>
    exact nextB _ (fun op hm => hok op (List.mem_cons_of_mem _ hm)) h (by simp [semSpec, SOp.tag]) (try0Seg p rest' ds out)
  | .tryAcq (m + 1) :: rest', hok =>
    by_cases hp : m + 1 ≤ p
    · exact nextB _ (fun op hm => hok op (List.mem_cons_of_mem _ hm)) h (by simp [semSpec, SOp.tag, hp])
        (tryLeSeg p m rest' ds out hp)
    · exact nextB _ (fun op hm => hok op (List.mem_cons_of_mem _ hm)) h (by simp [semSpec, SOp.tag, hp])
        (tryGtSeg p m rest' ds out hp)
  | .avail :: rest', hok =>
    exact nextB _ (fun op hm => hok op (List.mem_cons_of_mem _ hm)) h (by simp [semSpec, SOp.tag]) (availSeg p rest' ds out)
  | .count :: rest', hok =>
    exact nextB _ (fun op hm => hok op (List.mem_cons_of_mem _ hm)) h (by simp [semSpec, SOp.tag]) (countSeg p rest' ds out)
  | .permit :: rest', hok =>
    by_cases hp : 1 ≤ p
    · exact nextB _ (fun op hm => hok op (List.mem_cons_of_mem _ hm)) h
        (by rw [Nat.sub_add_cancel hp]; simp [semSpec, SOp.tag, hp]) (permitOkSeg p rest' ds out hp)
    · exact blockedB h (by simp [semSpec, hp]) (permitBlkSeg p rest' ds out hp)
  | .lock :: _, hok => exact absurd rfl (hok _ List.mem_cons_self).1
  | .lockNested :: _, hok => exact absurd rfl (hok _ List.mem_cons_self).2

/-- **`std.Semaphore.seqSpec`**: proven. -/
theorem semSeqSpec_proven : semSeqSpec := by
  intro k ops hops o ho
  rw [seqEnv_eq] at ho
  refine outcomes_of_good (B := B k ops) (Q := Q k ops) (hB k ops) ?_ o ho
  exact ⟨_, runF_of_runF1 (initSeg k ops), Or.inl ⟨k, ops, [], [], hops, by simp, rfl⟩⟩

end CatsEffectInLean.Proofs.Phase8.SemSeq
