import CatsEffectInLean.Proofs.Phase8.ACSeqK0
import CatsEffectInLean.Proofs.Phase8.ACSeqK1

/-!
# `std.AtomicCell.seqSpec` (Phase 8 batch 8.4, track P3)

`acSeqSpec_proven : acSeqSpec` (`Props/Phase7/AtomicCell.lean`, statement 1): for both
implementations (`AsyncImpl`, `ConcurrentImpl`), both factories (`of`, `empty`), every initial
value and every script in the domain of `seqSpec` (every operation; pure functions `+n` and
raising ones; effects that emit a marker, cede `j` times for any `j`, then succeed or raise), every
halt of the run over all fuel and `PChoice` schedules is `succeeded(fin)` with the trace of
`seqSpec`.

The proof: `ACSeqStep.acSeqSpec_of_segs` (the single-fiber schedule lemma, halt form, and the
case analysis of `stepSpec`) with the segments of `ACSeqK0` and `ACSeqK1` (symbolic runs
`sym_run_ac`, checked by the kernel; the cede loop of an effect by induction on `j`, `cfLoop`).
-/

namespace CatsEffectInLean.Proofs.Phase8.ACSeq

/-- **`std.AtomicCell.seqSpec`**: proven. -/
theorem acSeqSpec_proven : CatsEffectInLean.Props.Phase7.AtomicCell.acSeqSpec :=
  acSeqSpec_of_segs K0.segs K1.segs

end CatsEffectInLean.Proofs.Phase8.ACSeq
