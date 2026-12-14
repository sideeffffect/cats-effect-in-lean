import CatsEffectInLean.Proofs.Phase8.PollInFinalizer

/-!
# CE-0140 fixed twin (decision 39)

The fix is: a `poll` must not unmask a fiber that is running its finalizers (Scaladoc of
`uncancelable`, `K/MonadCancel.scala:259-262`: "Polling in the wrong order" is a no-op). The spec
mask model (`specMaskModel`, `Model/Fiber.lean`: fresh mask ids as `PureConc`, and
`finalizeMask` pushes the reserved id `0` that no `poll` holds) is that twin: the same `IOFiber`
mirror, only the mask and `poll` branches differ.

Kernel-checked here, on the inputs of `Proofs/Phase8/PollInFinalizer.lean`, for the schedule
family `fam`: all picks of task 0, 1 or 2, and `k` picks of task 0, one preemption, then picks
(`k < 60`), fuel 400 (63 schedules per input; the refutation uses `k = 4`):

* `fixed_guarantee`: the twin meets the claim of `guaranteeFinalizerOnce` (`count o 1 ≤ 1` and
  `count o 0 ≤ count o 1` in every completed run) for `k = 2`, `q = 6`;
* `fixed_bracket`: the twin meets the claim of `bracketReleaseOnce` for acquire `IO.pure(5)`,
  `use = 2`, `rel = 6`;
* `v371_guarantee`, `v371_bracket`: the v3.7.1 mirror (`counterMaskModel`) breaks both claims in
  some run of the family.

All schedules (exact outcome sets, `outcomesPList`): `test/Phase8/PollInFinalizerTwin.lean`
(compiled `#guard`; a kernel run of one exact set needed more than 16 GB, 2026-12-14).
-/

namespace CatsEffectInLean.Proofs.Phase8.PollInFinalizerFixed

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase6.Bracket
open CatsEffectInLean.Proofs.Phase8.PollInFinalizer

def done (o : Obs) : Bool := match o.summary with | .done _ => true | _ => false
def finClaim (o : Obs) : Bool := !done o || (count o 1 ≤ 1 && count o 0 ≤ count o 1)
def relClaim (o : Obs) : Bool := !done o || count o 1 == count o 0

/-- The schedule family. -/
def fam : List (List PChoice) :=
  [0, 1, 2].map (fun i => List.replicate 300 (.pick i)) ++
  (List.range 60).map fun k => List.replicate k (.pick 0) ++ [.preempt] ++ List.replicate 300 (.pick 0)

def allRuns {M : Type} (mm : MaskModel M) (a0 : IO) (g : Nat) (p : Obs → Bool) : Bool :=
  fam.all fun cs => ((runObsP {} mm (henv a0 pu) 400 cs (harness g 2 6)).map p).getD true

def someBreak {M : Type} (mm : MaskModel M) (a0 : IO) (g : Nat) (p : Obs → Bool) : Bool :=
  fam.any fun cs => ((runObsP {} mm (henv a0 pu) 400 cs (harness g 2 6)).map (fun o => !p o)).getD false

theorem fixed_guarantee : allRuns specMaskModel (.pure .unit) 1 finClaim = true := by decide +kernel
theorem fixed_bracket : allRuns specMaskModel (.pure (.nat 5)) 0 relClaim = true := by decide +kernel
theorem v371_guarantee : someBreak counterMaskModel (.pure .unit) 1 finClaim = true := by decide +kernel
theorem v371_bracket : someBreak counterMaskModel (.pure (.nat 5)) 0 relClaim = true := by decide +kernel

/-- All four checks (the list of `scripts/check_twin_checks.sh`). -/
theorem all_checks :
    allRuns specMaskModel (.pure .unit) 1 finClaim = true ∧
    allRuns specMaskModel (.pure (.nat 5)) 0 relClaim = true ∧
    someBreak counterMaskModel (.pure .unit) 1 finClaim = true ∧
    someBreak counterMaskModel (.pure (.nat 5)) 0 relClaim = true :=
  ⟨fixed_guarantee, fixed_bracket, v371_guarantee, v371_bracket⟩

end CatsEffectInLean.Proofs.Phase8.PollInFinalizerFixed
