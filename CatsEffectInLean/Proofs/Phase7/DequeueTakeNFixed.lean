import CatsEffectInLean.Proofs.Phase7.DequeueTakeN

/-!
# CE-0121 fixed-twin check (decision 39; `TwinChecks`; review batch 20, C2)

The fixed twin is variant `vFixedTakeN = 70` of `Std/Dequeue.lean` and `Std/PQueue.lean`: the
`tryTake*N` loop runs in `F.uncancelable(_ => loop(0, limit, Nil))` (the `possible_fix` of
`bugs/CE-0121.yaml`). The other methods are Cats Effect code.

Input: the refuting input of `DequeueTakeN.lean` (`bounded(10)`, one fiber `tryOffer 1`,
`tryOffer 2`, `tryTakeN(Some 2)`, plan `[(0, 0)]`, mode `cancelAll`). Schedules: the default
(`[]`), `takeNCs`, and two preemptions at steps `a + 1` and `a + b + 2` for `a ∈ {5, 6, 7}`,
`b ∈ {21, 24, 27}` (an `#eval` scan of `a < 12`, `b < 40` found the loss of v3.7.1 exactly at
`a ∈ {5, 6, 7}`, `b ∈ {21..27}`, and no loss for variant 70). The claim: the run stops within fuel
3000, ends `Succeeded(())`, and every offered element is removed (`noLoss`). Variant 70 meets it
for `Dequeue` and `PQueue` on every schedule; v3.7.1 (variant 0) does not (`old_takeN_fails_*`).
Supporting evidence for the bug record, not a registered property.
-/

namespace CatsEffectInLean.Proofs.Phase7

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.Dequeue
open CatsEffectInLean.Proofs.Phase7.Dequeue

/-- The claim of `noLoss` on one run, which must stop: `Succeeded(())` and nothing lost. -/
def takeNClaim (o : Option Obs) : Bool :=
  match o with
  | some o => doneB o && subMultiB (offeredOf o.out) (removedOf o.out)
  | none => false

/-- Two preemptions: after `a` steps, then after `b` more steps. -/
def takeNSched (a b : Nat) : List PChoice :=
  List.replicate a (.pick 0) ++ [.preempt] ++ List.replicate b (.pick 0) ++ [.preempt]

/-- The schedules of the check. -/
def takeNScheds : List (List PChoice) :=
  [[], takeNCs] ++ ([5, 6, 7].flatMap fun a => [21, 24, 27].map fun b => takeNSched a b)

/-- The claim for variant `v` on target `t`, every schedule of the check. -/
def takeNCheck (v : Nat) (t : Tgt) : Bool :=
  takeNScheds.all fun cs => takeNClaim (runK le v t takeNScripts [(0, 0)] .cancelAll cs)

set_option maxRecDepth 100000 in
theorem fixed_takeN_dq : takeNCheck CatsEffectInLean.Std.Dequeue.vFixedTakeN (.dq 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem fixed_takeN_pq : takeNCheck CatsEffectInLean.Std.Dequeue.vFixedTakeN (.pq 10) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- v3.7.1 fails the same check (`Dequeue`). -/
theorem old_takeN_fails_dq : takeNCheck 0 (.dq 10) = false := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- v3.7.1 fails the same check (`PQueue`). -/
theorem old_takeN_fails_pq : takeNCheck 0 (.pq 10) = false := by
  decide +kernel

/-- All checks of this module (the result theorem of `scripts/check_twin_checks.sh`). -/
theorem DequeueTakeNFixed.all_checks :
    takeNCheck CatsEffectInLean.Std.Dequeue.vFixedTakeN (.dq 10) = true ∧
    takeNCheck CatsEffectInLean.Std.Dequeue.vFixedTakeN (.pq 10) = true ∧
    takeNCheck 0 (.dq 10) = false ∧
    takeNCheck 0 (.pq 10) = false :=
  ⟨fixed_takeN_dq, fixed_takeN_pq, old_takeN_fails_dq, old_takeN_fails_pq⟩

end CatsEffectInLean.Proofs.Phase7
