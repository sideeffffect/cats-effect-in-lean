import CatsEffectInLean.Proofs.Phase8.ParTraverseFinalizers
import CatsEffectInLean.Model.ParTraverseFixed

/-!
# CE-0142 fixed twin: kernel checks on the witness (Phase 8, batch 8.6, track N)

Supporting evidence, not a registered property. `Model/ParTraverseFixed.lean` is a fix in the
style of the open upstream pull request typelevel/cats-effect#4736. On the input and schedule
of `parTraverseNWorkersFinished_refuted` (n = 2, `f(1) = never`, `f(2) = cede *> raise E3`,
default schedule):

* `v371_breaks`: v3.7.1 completes `Errored(E3)` before `Fin(1)` (the refutation).
* `fixed_meets`: the fixed twin completes `Errored(E3)` and `Fin(1)` is in the output: the root
  waits for the canceled sibling.
* `fixed_meets_cancel`: the same with `f(2) = cede *> canceled` (the self-cancel path, where
  #4736 drops `.start`): the fixed twin completes `Canceled` after `Fin(1)`.

The random search over inputs and schedules is `lake exe ptfinsmoke` (`tools/PtFinSmoke`).
-/

namespace CatsEffectInLean.Proofs.Phase8.ParTraverseFinalizers

open CatsEffectInLean.Model
open CatsEffectInLean.Model.ParTraverse
open CatsEffectInLean.Props.Phase6.ParTraverse (Base)
open CatsEffectInLean.Props.Phase8.ParTraverseFinalizers

/-- The run of the witness input with user environment wrapper `w` and behaviour table `bh`. -/
def witnessRun (w : UserEnv → UserEnv) (bh : Val → Nat × Base) (fuel : Nat) : Option Obs :=
  runObsP {} counterMaskModel (w (env (fun _ xs => xs) (finBehaved bh))) fuel []
    (parTraverseNIO 2 [.nat 1, .nat 2] FL.body.id)

/-- The self-cancel table: input 2 cedes, then cancels itself. -/
def witnessBhCanc : Val → Nat × Base
  | .nat 2 => (1, .canc)
  | _ => (0, .never)

set_option maxRecDepth 100000 in
theorem v371_breaks : violB [.nat 1, .nat 2] (witnessRun id witnessBh 150) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fixed_meets :
    (witnessRun fixedEnv witnessBh 400).map (fun o => (o.summary, o.out.contains (finV (.nat 1)),
      violB [.nat 1, .nat 2] (some o))) =
      some (.done (.errored { code := 3 }), true, false) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fixed_meets_cancel :
    (witnessRun fixedEnv witnessBhCanc 400).map (fun o => (o.summary, o.out.contains (finV (.nat 1)),
      violB [.nat 1, .nat 2] (some o))) =
      some (.done .canceled, true, false) := by
  decide +kernel

end CatsEffectInLean.Proofs.Phase8.ParTraverseFinalizers
