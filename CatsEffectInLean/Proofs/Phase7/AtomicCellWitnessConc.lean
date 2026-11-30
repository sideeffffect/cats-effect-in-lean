import CatsEffectInLean.Proofs.Phase7.AtomicCellDefs

/-!
# `AtomicCell`: witnesses and wrong-function tests of the concurrent statements (Phase 7, track A)

Decision 53 witnesses and review-rubric wrong-function tests for `acExclusive`, `acNoLostUpdate`,
`acTwin` (`Props/Phase7/AtomicCell.lean`). The table is in `Proofs/Phase7/AtomicCellWitness.lean`.
Kernel runs (`decide +kernel`); lean_lib `TwinChecks`.
-/

namespace CatsEffectInLean.Proofs.Phase7.AtomicCellWitnessConc

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.AtomicCell
open CatsEffectInLean.Proofs.Phase7.AtomicCellDefs
open CatsEffectInLean.Std.AtomicCell (AL vcode)

/-- An even id: `u0` throws when it is called (the counted effect raises after `enter`). -/
def g0 : Nat := 2

set_option maxRecDepth 100000 in
/-- `acExclusive` is not vacuous: `u0` meets `UserOK`, and a counted effect runs (`highest = 1`). -/
theorem excl_sat :
    UserOK u0 ∧ highest (runOn (envU u0) (prog 0 0 (.nat 0) [.counted 5 g0] [.join 0]) 200 []) = 1 :=
  ⟨userOK_u0, by decide +kernel⟩

/-- A public library closure that takes several run-loop iterations: `_ => AtomicCell[IO].of(0)`. -/
def gl : Nat := (AL.opNew 0 (.nat 0)).id

set_option maxRecDepth 100000 in
/-- Wrong function (variant 100: `evalModify` without the lock): two counted effects run at once. -/
theorem excl_nolock : ¬ acExclusiveV 100 :=
  breaks_of_exclBad 100 0 0 (.nat 0) [.counted 5 gl, .counted 5 gl] [.join 0, .join 1] 300
    (List.replicate 23 (.pick 0) ++ [.preempt]) (by decide) (by decide +kernel)

def nluUs : List IncUse := [.pure 4 true, .eff 5 1 0, .reader 1, .pure 6 false, .eff 3 0 3]
def nluAs : List Act := [.join 0, .join 1, .join 2, .join 3, .join 4]

set_option maxRecDepth 100000 in
/-- `acNoLostUpdate` is not vacuous: the hypotheses hold, the run ends `Succeeded(7)` (two `+1`
updates joined), the conclusion holds, and the reader saw `[6, 7]`. -/
theorem nlu_sat :
    (∀ x ∈ nluUs, x.valid = true) ∧ AllEnded nluUs.length nluAs ∧
    (runOn envB (prog 0 0 (.nat 5) (nluUs.map IncUse.toUse) nluAs) 400 []).halt =
      some (.done (.succeeded (.nat 7))) ∧
    nluOk 5 nluUs nluAs (runOn envB (prog 0 0 (.nat 5) (nluUs.map IncUse.toUse) nluAs) 400 []) = true ∧
    okJoined nluUs (outOf (runOn envB (prog 0 0 (.nat 5) (nluUs.map IncUse.toUse) nluAs) 400 [])) = 2 ∧
    readsOf (outOf (runOn envB (prog 0 0 (.nat 5) (nluUs.map IncUse.toUse) nluAs) 400 [])) 2 = [.nat 6, .nat 7] := by
  refine ⟨by decide, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro j hj
  simp only [nluUs, List.length_cons, List.length_nil] at hj
  left
  simp only [nluAs, List.mem_cons, Act.join.injEq, List.not_mem_nil, or_false]
  omega

set_option maxRecDepth 100000 in
/-- Wrong function: an `update` that drops its write breaks `acNoLostUpdate`. -/
theorem nlu_update_drops : ¬ acNoLostUpdateV (vcode 4 2) :=
  breaks_of_nluBad _ 0 0 5 [.pure 4 true] [.join 0] 300 (by decide) (by decide) (by decide)
    (fun j hj => by
      simp only [List.length_cons, List.length_nil] at hj
      left; simp; omega)
    (by decide +kernel)

/-- The twin program: a counted `evalUpdate` and a `get`. -/
def tw (k : Nat) : Sched CounterMask :=
  runOn (envU u0) (prog k 0 (.nat 1) [.counted 5 g0, .op 0 .unit] [.join 0, .join 1]) 600 []

set_option maxRecDepth 100000 in
/-- `acTwin` is not vacuous: `u0` meets `UserOK`; both implementations halt `Succeeded(1)` with the
same trace on this program. -/
theorem twin_sat :
    UserOK u0 ∧ (tw 0).halt = some (.done (.succeeded (.nat 1))) ∧
      (tw 1).halt = some (.done (.succeeded (.nat 1))) ∧ outOf (tw 0) = outOf (tw 1) :=
  ⟨userOK_u0, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Every check of this module. -/
theorem all_checks : ¬ acExclusiveV 100 ∧ ¬ acNoLostUpdateV (vcode 4 2) :=
  ⟨excl_nolock, nlu_update_drops⟩

end CatsEffectInLean.Proofs.Phase7.AtomicCellWitnessConc
