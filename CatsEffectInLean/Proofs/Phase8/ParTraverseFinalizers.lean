import CatsEffectInLean.Props.Phase8.ParTraverseFinalizers

/-!
# `parTraverseN` returns an error before a canceled sibling finished: refuted (CE-0142)

`Props.Phase8.ParTraverseFinalizers.parTraverseNWorkersFinished` is false.

Witness: `parTraverseN(2)(List(1, 2))(f)` with `f(1) = IO.never` and `f(2) = IO.cede *> raise(E3)`
(both inside the harness: `Start` first, `onCancel(Fin)` around the body). Schedule: the default
one (every choice `pick 0`, no preemption); fuel 150.

The worker of input 2 fails. Its `guaranteeCase` finalizer (`GenConcurrent.scala:192-203`) wins
`preempt.complete(Some(e))` and runs `result.complete(oc) <* cancelAll(Some(e))`. The root waits
in `results.flatMap(_.sequence)` (`:245`) on the result of input 1. `cancelAll` (`:154-164`)
first completes that result with `Errored(e)` (`result.complete(causeOC)`) and only then cancels
the worker of input 1 (`fiber.cancel`). The completion wakes the root: it reads `Errored(e)`,
`embed` raises `e`, and the root completes `Errored(E3)`. The worker of input 1 emitted `Start(1)`
but not `Fin(1)`: its `onCancel` finalizer has not run when the traversal returns.
-/

namespace CatsEffectInLean.Proofs.Phase8.ParTraverseFinalizers

open CatsEffectInLean.Model
open CatsEffectInLean.Model.ParTraverse
open CatsEffectInLean.Props.Phase6.ParTraverse (Base)
open CatsEffectInLean.Props.Phase8.ParTraverseFinalizers

/-- A run that breaks the statement: the root completed, and some input has more `Start` than
`Done` and `Fin` events. -/
def violB (as : List Val) : Option Obs → Bool
  | some o =>
    (match o.summary with
     | .done _ => true
     | _ => false) &&
    as.any fun a => decide (o.out.count (doneV a) + o.out.count (finV a) < o.out.count (startV a))
  | none => false

/-- One run with `violB` refutes the statement. -/
theorem breaks (ord : List Val → List Val → List Val) (hord : ∀ all xs, (ord all xs).Perm xs)
    (n : Nat) (as : List Val) (bh : Val → Nat × Base) (hn : 1 ≤ n) (fuel : Nat) (cs : List PChoice)
    (h : violB as (runObsP {} counterMaskModel (env ord (finBehaved bh)) fuel cs
      (parTraverseNIO n as FL.body.id)) = true) :
    ¬ parTraverseNWorkersFinished := by
  intro H
  cases hr : runObsP {} counterMaskModel (env ord (finBehaved bh)) fuel cs
      (parTraverseNIO n as FL.body.id) with
  | none => simp [hr, violB] at h
  | some o =>
    rw [hr] at h
    simp only [violB, Bool.and_eq_true, List.any_eq_true, decide_eq_true_eq] at h
    obtain ⟨hd, a, ha, hlt⟩ := h
    have hdone : ∃ oc, o.summary = .done oc := by
      cases hs : o.summary <;> simp_all
    have := H ord hord n as bh hn o ⟨fuel, cs, hr⟩ hdone a ha
    omega

/-- The behaviour table of the witness. -/
def witnessBh : Val → Nat × Base
  | .nat 2 => (1, .err { code := 3 })
  | _ => (0, .never)

set_option maxRecDepth 100000 in
theorem parTraverseNWorkersFinished_refuted : ¬ parTraverseNWorkersFinished :=
  breaks (fun _ xs => xs) (fun _ xs => List.Perm.refl xs) 2 [.nat 1, .nat 2] witnessBh
    (by decide) 150 [] (by decide +kernel)

end CatsEffectInLean.Proofs.Phase8.ParTraverseFinalizers
