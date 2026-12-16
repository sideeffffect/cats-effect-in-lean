import CatsEffectInLean.Proofs.Phase8.DequeueZeroFifo
import CatsEffectInLean.Std.DequeueFixedZero

/-!
# CE-0148: the fixed twin keeps the order (Phase 8, track N9; review batch 33 N3)

The harness of `Props/Phase8/DequeueZeroFifo.lean` (the CE test "respect fifo order with zero
capacity", `QueueSuite.scala:155-167`), with `Dequeue.bounded(0)` of variant 71
(`Std/DequeueFixedZero.lean`: `_take` releases the next offerer only if `size - 1 < capacity`, the
check of `Queue.scala:441` that `Dequeue.scala:208-212` lacks). The environment is the track N8
environment with `Dequeue.env` replaced by `fixEnv`.

Kernel runs (`decide +kernel`, fuel 3000, the default schedule `[]`, as `dqZeroFifo_refuted`):

| Run | `k` | v3.7.1 (`DequeueZeroFifo`) | variant 71 |
|---|---|---|---|
| `fixed4_run` | 4 | `[0, 1, 3, 2]` (`dqZeroFifo_refuted`) | `[0, 1, 2, 3]` |
| `fixed5_run` | 5 | `[0, 1, 3, 2, 4]` (record) | `[0, 1, 2, 3, 4]` |

So on the refuting input the only change is the missing check, and the fixed twin meets the
conclusion of `ZeroFifoT`. This is evidence for the `cause` of `bugs/CE-0148.yaml`; it is not a
proof of `ZeroFifoT` for the fixed twin (all `k`, all schedules).
-/

namespace CatsEffectInLean.Proofs.Phase8.DequeueZeroFifoFixed

open CatsEffectInLean.Model
open CatsEffectInLean.Std
open CatsEffectInLean.Std.DequeueFixedZero
open CatsEffectInLean.Props.Phase8.DequeueZeroFifo
open CatsEffectInLean.Props.Phase7.Dequeue (Tgt newIO harnessU)
open CatsEffectInLean.Proofs.Phase8.DequeueZeroFifo (goodB)

/-- The track N8 environment with the fixed twin of `Dequeue`. -/
def zenvF : UserEnv := harnessZ (fixEnv (PQueue.env PQueue.natLe (QueueFactory.env harnessU)))

/-- The root with `Dequeue.bounded(0)` of variant 71. -/
def rootZF (k : Nat) : IO := .flatMap (newIO vFixedZero (.dq 0)) (ZL.afterNew k).fn

/-- The run of the test with `k` offerers on the fixed twin, schedule `cs`, fuel 3000. -/
def runZF (k : Nat) (cs : List PChoice) : Option Obs :=
  runObsP {} counterMaskModel zenvF 3000 cs (rootZF k)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The fixed twin keeps the order on the refuting input (`k = 4`, default schedule). -/
theorem fixed4_run : goodB 4 (runZF 4 []) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
/-- The fixed twin keeps the order with `k = 5` (the CE test itself). -/
theorem fixed5_run : goodB 5 (runZF 5 []) = true := by
  decide +kernel

end CatsEffectInLean.Proofs.Phase8.DequeueZeroFifoFixed
