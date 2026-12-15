/-!
# Fuel-bounded fixpoint for tactic code (track K, review batch 23 C4)

The tactics of `SymRun.lean` and `SyncHandoffTactic.lean` are heavy modules (lean_lib
`HeavyProofs`): `import Lean` in a default-target module puts the whole Lean library in the
`lake check --paranoid` export, and nanoda needs more than 20 GB for it. A heavy module must have no
`partial` or `unsafe` constant (`tools/ModuleAxioms.lean`; Lean 4.35 adds `<f>._unsafe_rec` with
safety `partial` for every recursive `def`). So the recursive tactic functions are written with
`fuelFix`: no recursive `def`, only `Nat.rec`.

`fuelFix fuel out F` is `F (F (… (F out)))` (`fuel` times): `F self` is one step of the function,
with `self` for the recursive calls; `out` is the result when the fuel is used up (the tactics throw
an error). The compiled code builds the `fuel` levels on each top-level call (some milliseconds
for 10,000 levels); the recursive calls inside use the levels already built. So the mutually
recursive functions of one tactic are one `fuelFix` over a structure of functions.
-/

namespace CatsEffectInLean.Proofs.Phase8

universe u

/-- `F` applied `fuel` times to `out`. -/
def fuelFix {α : Type u} (fuel : Nat) (out : α) (F : α → α) : α :=
  Nat.rec (motive := fun _ => α) out (fun _ ih => F ih) fuel

theorem fuelFix_succ {α : Type u} (fuel : Nat) (out : α) (F : α → α) :
    fuelFix (fuel + 1) out F = F (fuelFix fuel out F) := rfl

end CatsEffectInLean.Proofs.Phase8
