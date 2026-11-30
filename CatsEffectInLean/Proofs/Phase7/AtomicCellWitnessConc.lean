import CatsEffectInLean.Proofs.Phase7.AtomicCellDefs

/-!
# `AtomicCell`: witnesses and wrong-function tests of the concurrent statements (Phase 7, track A)

Decision 53 witnesses and review-rubric wrong-function tests for `acExclusive`, `acNoLostUpdate`,
`acTwin` (`Props/Phase7/AtomicCell.lean`). The table is in `Proofs/Phase7/AtomicCellWitness.lean`.
Kernel runs (`decide +kernel`); lean_lib `HeavyProofs` (decision 69).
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

def nluUs : List IncUse := [.pure 4 true, .eff 5 0 0, .reader 0]
def nluAs : List Act := [.join 0, .join 1, .join 2]

/-- The witness run of `acNoLostUpdate`: it ends `Succeeded(7)`, both `+1` updates were joined
`Succeeded`, and the conclusion holds (one kernel run). -/
def nluWit : Bool :=
  let s := runOn envB (prog 0 0 (.nat 5) (nluUs.map IncUse.toUse) nluAs) 400 []
  s.halt == some (.done (.succeeded (.nat 7))) && nluOk 5 nluUs nluAs s && okJoined nluUs (outOf s) == 2

set_option maxRecDepth 100000 in
/-- `acNoLostUpdate` is not vacuous: the hypotheses hold and the witness run reaches the
interesting case (`nluWit`). -/
theorem nlu_sat : (∀ x ∈ nluUs, x.valid = true) ∧ AllEnded nluUs.length nluAs ∧ nluWit = true := by
  refine ⟨by decide, ?_, by decide +kernel⟩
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

/-- The twin witness: a counted `evalUpdate` on both implementations halts `Succeeded(1)`, with
the same trace (one kernel run). -/
def twinWit : Bool :=
  let a := runOn (envU u0) (prog 0 0 (.nat 1) [.counted 5 g0] [.join 0]) 600 []
  let b := runOn (envU u0) (prog 1 0 (.nat 1) [.counted 5 g0] [.join 0]) 600 []
  a.halt == some (.done (.succeeded (.nat 1))) && b.halt == a.halt && outOf a == outOf b

set_option maxRecDepth 100000 in
/-- `acTwin` is not vacuous: `u0` meets `UserOK`, and both implementations halt alike (`twinWit`). -/
theorem twin_sat : UserOK u0 ∧ twinWit = true := ⟨userOK_u0, by decide +kernel⟩

/-- Every check of this module. -/
theorem all_checks : ¬ acExclusiveV 100 ∧ ¬ acNoLostUpdateV (vcode 4 2) ∧ nluWit = true ∧ twinWit = true :=
  ⟨excl_nolock, nlu_update_drops, nlu_sat.2.2, twin_sat.2⟩

end CatsEffectInLean.Proofs.Phase7.AtomicCellWitnessConc
