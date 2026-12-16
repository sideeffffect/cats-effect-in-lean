import CatsEffectInLean.Props.Phase8.DequeueZeroFifo
/-!
# `Dequeue.bounded(0)` fails the zero-capacity FIFO test of `Queue` (Phase 8, track N8, CE-0148)

Kernel runs (`decide +kernel`, fuel 3000, the default schedule `[]`): `HeavyProofs`.

| Run | Target | `k` | Result |
|---|---|---|---|
| `dqZeroFifo_refuted` | `Dequeue.bounded(0)` | 4 | `[0, 1, 3, 2]` |
| `qSync_run` | `Queue.synchronous` (twin, the CE test) | 5 | `[0, 1, 2, 3, 4]` |
| `qBounded0_run` | `Queue.bounded(0)` | 5 | `[0, 1, 2, 3, 4]` |
| `dqZero3_run` | `Dequeue.bounded(0)` | 3 | `[0, 1, 2]` (the order breaks from 4 offerers) |
-/

namespace CatsEffectInLean.Proofs.Phase8.DequeueZeroFifo

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Std
open CatsEffectInLean.Props.Phase8.DequeueZeroFifo
open CatsEffectInLean.Props.Phase7.Dequeue (Tgt)

/-- The run of the test with `k` offerers on `t`, schedule `cs`, fuel 3000. -/
def runZ (t : Tgt) (k : Nat) (cs : List PChoice) : Option Obs :=
  runObsP {} counterMaskModel zenv 3000 cs (rootZ t k)

/-- The expected result. -/
def expected (k : Nat) : Val := listV ((List.range k).map Val.nat)

/-- `true` if the run succeeds with a result other than `[0, ..., k - 1]`. -/
def badB (k : Nat) : Option Obs → Bool
  | some o =>
    match o.summary with
    | .done (.succeeded r) => !(r == expected k)
    | _ => false
  | none => false

/-- `true` if the run succeeds with `[0, ..., k - 1]`. -/
def goodB (k : Nat) : Option Obs → Bool
  | some o =>
    match o.summary with
    | .done (.succeeded r) => r == expected k
    | _ => false
  | none => false

/-- One bad run refutes `ZeroFifoT t`. -/
theorem zero_breaks (t : Tgt) (k : Nat) (cs : List PChoice) (h : badB k (runZ t k cs) = true) :
    ¬ ZeroFifoT t := by
  intro H
  unfold badB at h
  split at h
  · rename_i o hr
    split at h
    · rename_i r hs
      have := H k o ⟨3000, cs, hr⟩ r hs
      subst this
      simp [expected] at h
    · exact absurd h (by simp)
  · exact absurd h (by simp)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- CE-0148: `Dequeue.bounded(0)` with 4 offerers returns `[0, 1, 3, 2]`. -/
theorem dqZeroFifo_refuted : ¬ dqZeroFifo :=
  zero_breaks (.dq 0) 4 [] (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The twin: `Queue.synchronous` keeps the order (one run). -/
theorem qSync_run : goodB 5 (runZ (.q .synchronous) 5 []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The twin: `Queue.bounded(0)` keeps the order (one run). -/
theorem qBounded0_run : goodB 5 (runZ (.q (.bounded 0)) 5 []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- `Dequeue.bounded(0)` with 3 offerers keeps the order (one run): the order breaks from 4. -/
theorem dqZero3_run : goodB 3 (runZ (.dq 0) 3 []) = true := by
  decide +kernel

end CatsEffectInLean.Proofs.Phase8.DequeueZeroFifo
