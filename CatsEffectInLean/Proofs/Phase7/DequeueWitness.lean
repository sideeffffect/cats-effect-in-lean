import CatsEffectInLean.Proofs.Phase7.DequeueDefs

/-!
# `Dequeue`, `PQueue`: witnesses and wrong-function checks (Phase 7, track D)

For each registered statement: a satisfying run of v3.7.1 (`*_sat`: the claim holds on that run;
the statement is not vacuous) and a mirror variant that breaks the full statement (`*_wrong`:
`¬ Statement` with the variant, decision 63 wrong-function test). Kernel runs (`decide +kernel`,
fuel 3000): in lean_lib `HeavyProofs` (decision 69; not the default build).

| Statement | Satisfying run | Wrong function |
|---|---|---|
| `dqSeqSpec` | `dqAllScript` on `bounded(10)`, `unbounded`; a blocked offer (`bounded(1)`); `bounded(0)` | battery A, B (58 rows) |
| `dqNoLoss` | producer + consumer, `bounded(1)`, the consumer canceled | `takeFront` doubles (refuted on v3.7.1: CE-0121, `DequeueTakeN`) |
| `dqNoLossNoTakeN` | `dqNoLoss_sat` (no `tryTake*N`) | `takeFront` doubles |
| `dqNoDup` | producer + consumer | `offerBack` doubles |
| `dqFifo` | producer + consumer, `bounded(2)`, both consumers | `offerBack` doubles |
| `dqNoDeadlock` | front producer + back consumer | `bounded` hangs |
| `dqTakerLiveness` | front producer + back consumer, joined | `offerBack` drops |
| `dqQueueTwin` | one script of the `Queue` methods, `cap` 1, 2, unbounded | `takeFront` drops differs (one run); kernel refutation of a one-sided variant: `DequeueTwin.twin_oneSided` (review batch 20, C3) |
| `pqSeqSpec` | `pqAllScript`; duplicates | battery C (30 rows) |
| `pqNoLoss` | producer + consumer, `bounded(1)` | `take` doubles (refuted on v3.7.1: CE-0121, `DequeueTakeN`) |
| `pqNoLossNoTakeN` | `pqNoLoss_sat` (no `tryTake*N`) | `take` doubles |
| `pqNoDup` | producer + consumer | `offer` doubles |
| `pqNoDeadlock` | producer + consumer | `bounded` hangs |
| `pqTakerLiveness` | producer + consumer, joined | `offer` drops |
-/

namespace CatsEffectInLean.Proofs.Phase7.DequeueWitness

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.Dequeue
open CatsEffectInLean.Proofs.Phase7.Dequeue
open CatsEffectInLean.Std.Dequeue (vcode)

/-- A claim on a run that stops. -/
def okRun (f : Obs → Bool) (o : Option Obs) : Bool :=
  match o with
  | some o => f o
  | none => false

def P : List Op := [.op (.offer false (nv 1)), .op (.offer false (nv 2))]
def PF : List Op := [.op (.offer true (nv 1)), .op (.offer false (nv 2))]
def C : List Op := [.op (.take false), .op (.take false)]
def CB : List Op := [.op (.take true), .op (.take false)]
def PQs : List Op := [.op (.offer false (nv 3)), .op (.offer false (nv 1))]
def S3 : List Op := [.op (.offer false (nv 1)), .op (.offer false (nv 2)), .op (.take false)]
def S1 : List Op := [.op (.offer false (nv 1))]

theorem anyOps (scripts : List (List Op)) : ∀ s ∈ scripts, ∀ op ∈ s, AnyOp op := fun _ _ _ _ => trivial

/-! ## `Dequeue` -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem dqSeq_sat :
    dqSeqGood 0 (.dq 10) dqAllScript = true ∧ dqSeqGood 0 .dqU dqAllScript = true ∧
    dqSeqGood 0 (.dq 1) [.op (.offer false (nv 1)), .op (.offer true (nv 2))] = true ∧
    dqSeqGood 0 (.dq 0) [.op (.tryOffer true (nv 1)), .op (.take true)] = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem dqNoLoss_sat :
    okRun (fun o => doneB o && !lossB (some o)) (runK le 0 (.dq 1) [P, C] [(2, 1)] .cancelAll []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem dqNoLoss_wrong : ¬ NoLossV le (vcode 5 3) DqKind :=
  noLoss_breaks le _ DqKind (.dq 10) [S3] [(10, 0)] [] (.inl ⟨10, rfl⟩) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem dqNoDup_sat : okRun (fun o => doneB o && !dupB [P, C] (some o)) (runK le 0 (.dq 1) [P, C] [] .cancelAll []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem dqNoDup_wrong : ¬ NoDupV le (vcode 0 3) DqKind AnyOp :=
  noDup_breaks le _ DqKind AnyOp (.dq 10) [S1] [(10, 0)] .cancelAll [] (.inl ⟨10, rfl⟩) (anyOps _) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem dqFifo_sat :
    okRun (fun o => doneB o && !fifoBadB [P, C] (some 1) 0 (some o) && !fifoBadB [P, C] none 0 (some o))
      (runK le 0 (.dq 2) [P, C] [] .cancelAll []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem dqFifo_wrong : ¬ FifoV le (vcode 0 3) DqKind :=
  fifo_breaks le _ DqKind (.dq 10) [P] [(10, 0)] [] none 0 (.inl ⟨10, rfl⟩) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem dqNoDeadlock_sat : okRun doneB (runK le 0 (.dq 1) [PF, CB] [] .cancelAll []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem dqNoDeadlock_wrong : ¬ NoDeadlockV le (vcode 14 1) DqKind AnyOp :=
  noDeadlock_breaks le _ DqKind AnyOp (.dq 1) [P] [] [] (.inl ⟨1, rfl⟩) (anyOps _) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem dqLive_sat : okRun (fun o => doneB o && liveOkB [PF, CB] [] o) (runK le 0 (.dq 1) [PF, CB] [] (.join [1]) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem dqLive_wrong : ¬ TakerLivenessV le (vcode 0 2) DqKind AnyOp :=
  live_breaks le _ DqKind AnyOp (.dq 1) [P, C] [] [] (.inl ⟨1, rfl⟩)
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> exact ⟨by decide, fun _ _ => trivial⟩)
    (by decide) (by decide +kernel)

/-- One script of the `Queue` methods (statement 8). -/
def TW : List Op := [.op (.offer false (nv 1)), .op (.offer false (nv 2)), .op (.tryOffer false (nv 3)),
  .op (.take false), .op (.tryTake false), .op .size, .op (.tryTake false)]

/-- The two twins give the same run on `TW` (default schedule). -/
def sameTW (v : Nat) (a b : Tgt) : Bool :=
  match run1 le v a TW, run1 le 0 b TW with
  | some x, some y => x.summary == y.summary && x.out == y.out
  | _, _ => false

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem dqTwin_sat :
    sameTW 0 (.dq 2) (.q (.boundedConc 2)) = true ∧ sameTW 0 .dqU (.q .unboundedConc) = true ∧
    sameTW 0 (.dq 1) (.q (.boundedConc 1)) = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- A wrong dequeue (`takeFront` drops) is not a twin of the queue on the same script. -/
theorem dqTwin_wrong : sameTW (vcode 5 2) (.dq 2) (.q (.boundedConc 2)) = false := by
  decide +kernel

/-! ## `PQueue` (order `natLe`; the statements quantify over all orders) -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pqSeq_sat :
    pqSeqGood 0 (.pq 10) pqAllScript = true ∧ pqSeqGood 0 .pqU pqAllScript = true ∧
    pqSeqGood 0 (.pq 3) [.op (.offer false (nv 2)), .op (.offer false (nv 2)), .op (.offer false (nv 1)),
      .op (.tryTakeN false 0)] = true :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pqNoLoss_sat :
    okRun (fun o => doneB o && !lossB (some o)) (runK le 0 (.pq 1) [PQs, C] [(2, 1)] .cancelAll []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pqNoLoss_wrong : ¬ ∀ le', NoLossV le' (vcode 2 3) PqKind := fun H =>
  noLoss_breaks le _ PqKind (.pq 10) [S3] [(10, 0)] [] (.inl ⟨10, rfl⟩) (by decide +kernel) (H le)

/-! `noLoss` without `tryTake*N` (statements 3b, 10b; `dqNoLoss`, `pqNoLoss` are refuted, CE-0121).
Satisfying runs: `dqNoLoss_sat`, `pqNoLoss_sat` (their scripts have no `tryTake*N`). -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem dqNoLossNoTakeN_wrong : ¬ NoLossOpsV le (vcode 5 3) DqKind NotTakeN :=
  noLossOps_breaks le _ DqKind NotTakeN (.dq 10) [S3] [(10, 0)] [] (.inl ⟨10, rfl⟩) (by decide)
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pqNoLossNoTakeN_wrong : ¬ ∀ le', NoLossOpsV le' (vcode 2 3) PqKind NotTakeN := fun H =>
  noLossOps_breaks le _ PqKind NotTakeN (.pq 10) [S3] [(10, 0)] [] (.inl ⟨10, rfl⟩) (by decide)
    (by decide +kernel) (H le)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pqNoDup_sat : okRun (fun o => doneB o && !dupB [PQs, C] (some o)) (runK le 0 (.pq 1) [PQs, C] [] .cancelAll []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pqNoDup_wrong : ¬ ∀ le', NoDupV le' (vcode 0 3) PqKind PqOp := fun H =>
  noDup_breaks le _ PqKind PqOp (.pq 10) [S1] [(10, 0)] .cancelAll [] (.inl ⟨10, rfl⟩)
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs; exact pqOp_of _ (by decide))
    (by decide +kernel) (H le)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pqNoDeadlock_sat : okRun doneB (runK le 0 (.pq 1) [PQs, C] [] .cancelAll []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pqNoDeadlock_wrong : ¬ ∀ le', NoDeadlockV le' (vcode 7 1) PqKind PqOp := fun H =>
  noDeadlock_breaks le _ PqKind PqOp (.pq 1) [PQs] [] [] (.inl ⟨1, rfl⟩)
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs; exact pqOp_of _ (by decide))
    (by decide +kernel) (H le)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pqLive_sat : okRun (fun o => doneB o && liveOkB [PQs, C] [] o) (runK le 0 (.pq 1) [PQs, C] [] (.join [1]) []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem pqLive_wrong : ¬ ∀ le', TakerLivenessV le' (vcode 0 2) PqKind PqOp := fun H =>
  live_breaks le _ PqKind PqOp (.pq 1) [PQs, C] [] [] (.inl ⟨1, rfl⟩)
    (by intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> exact ⟨by decide, pqOp_of _ (by decide)⟩)
    (by decide) (by decide +kernel) (H le)

end CatsEffectInLean.Proofs.Phase7.DequeueWitness
