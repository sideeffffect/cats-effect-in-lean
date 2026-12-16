import CatsEffectInLean.Props.Phase8.ResourceGuaranteeCase

/-!
# CE-0146: `Resource#guaranteeCase` does not release when `fin` throws for `Succeeded`

## Refutation (`guaranteeCaseReleasesOnFinError_refuted`)

Input (`wR`, `wRes`): `this` = `Resource.make(IO.pure(1))(_ => IO.delay(emit 101))` (acquire `0`,
release builder `0`, user function `3` emits `101`); `fin` = `Bind` function `4`:
`Canceled() => Resource.unit`, `Succeeded(_) => throw UserError(5)`. Root:
`this.guaranteeCase(fin).use_` (`mirrorRoot 4`). Schedule: FIFO (one fiber).

1. `use_` = `F.bracketFull(resource)(...)(...)` with `resource` = the `applyFull` lambda
   (`Resource.scala:173-183`, `:596`).
2. The lambda builds `poll(this.allocatedCase).guaranteeCase(pf)` (`:597`). `IO#guaranteeCase`
   calls `pf(Outcome.canceled)` = `fin(Canceled()).use_` = `F.unit` (`IO.scala:525`).
3. `allocatedCase` acquires `b = 1` and returns `(1, rel2)`.
4. The `flatTap` of `IO#guaranteeCase` (`IO.scala:529`) calls `pf(Succeeded(IO.pure((1, rel2))))`:
   `fin(Outcome.Succeeded(...))` throws `e` before `.handleErrorWith { ... }` (`:599`) exists.
5. The run loop makes `e` the error of that `flatMap`; the acquire of `bracketFull` fails, so
   there is no release. The run ends `Errored(e)` with no output.

The statement says `Errored(e)` and output `[101]`.

On the real library (`reproducers/CE-0146/Repro.scala`): `use_`, `allocated` and
`MonadCancel[Resource].guaranteeCase` give `Left(Boom)` and the release flag stays `false`, on
v3.7.1, series/3.x and series/3.7.x (PR #4630 does not touch this site).

## The statement is not hollow

* Mirror, returning case (`mirror_ret_run`): `fin(Succeeded(_)) = Resource.unit` gives
  `Succeeded(())` and output `[101]`, as case 1 says.
* Fixed twin (`fixedRoot`, `GLam.allocFixed`): case `Succeeded` =
  `(F.unit >> fin(...).use_).handleErrorWith { ... }`. On the same input it ends `Errored(e)`
  with output `[101]` (`fixed_throw_run`), and with the returning `fin` it ends `Succeeded(())`
  with output `[101]` (`fixed_ret_run`).
* Wrong functions (`wrong_*`): an implementation that always raises, always cancels, or never
  calls `fin` (`use_` of `this` only) does not meet the statement. "Never release" is the v3.7.1
  refutation itself.
-/

namespace CatsEffectInLean.Proofs.Phase8.ResourceGuaranteeCase

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Model.Resource
open CatsEffectInLean.Model.ResourceUse
open CatsEffectInLean.Model.ResourceGuarantee
open CatsEffectInLean.Props.Phase8.ResourceThrow (EmitRelease)
open CatsEffectInLean.Props.Phase8.ResourceGuaranteeCase

/-! ## Witness -/

/-- The error of `fin`: `UserError(5)`. -/
def e5 : Err := { code := 5 }

/-- The witness user code: function `3` emits `101` (the release); `Bind` function `4` is `fin`:
`Resource.unit` for every outcome except `Succeeded`, which gives `bo`; acquire `IO.pure(1)`;
release builder `_ => IO.delay(3)`. -/
def wR (bo : Except Err Res) : REnv where
  user := { call := fun k _ _ =>
    if k == 3 then { effects := [.emit (.nat 101)], out := .ret .unit } else { out := .throw { code := 0 } } }
  bind := fun k x =>
    if k == 4 then
      match x with
      | .ocSucceeded _ => bo
      | _ => .ok (.pure .unit)
    else .error { code := 0 }
  acquire := fun _ => .pure (.nat 1)
  release := fun _ _ => .ok (.delay (uid 3))

/-- `this` = `Resource.make(acquire 0)(release 0)`. -/
def wRes : Res := Res.make 0 0

theorem w_acq (bo : Except Err Res) : (wR bo).acquire 0 = .pure (.nat 1) := rfl

theorem w_emit (bo : Except Err Res) : EmitRelease (wR bo) 0 (.nat 1) 3 101 :=
  ⟨rfl, fun _ _ => rfl⟩

theorem w_canc (bo : Except Err Res) : (wR bo).bind 4 .ocCanceled = .ok (.pure .unit) := rfl

/-- A refutation from one run of the throwing `fin`. -/
theorem refute_throw (envOf : REnv → Res → UserEnv) (rootOf : Nat → IO) (e : Err)
    (he : e.isNonFatal = true) (fuel : Nat) (o : Obs)
    (hrun : runObs {} counterMaskModel (envOf (wR (.error e)) wRes) fuel [] (rootOf 4) = some o)
    (hne : ¬ (o.summary = .done (.errored e) ∧ o.out = [.nat 101])) :
    ¬ ReleaseOnFinErrorWith envOf rootOf := by
  intro h
  exact hne ((h (wR (.error e)) 0 0 4 3 101 (.nat 1) o (w_acq _) (w_emit _) (w_canc _)
    ⟨fuel, [], by simp, hrun⟩).2 e he rfl)

/-- A refutation from one run of the returning `fin`. -/
theorem refute_ret (envOf : REnv → Res → UserEnv) (rootOf : Nat → IO) (fuel : Nat) (o : Obs)
    (hrun : runObs {} counterMaskModel (envOf (wR (.ok (.pure .unit))) wRes) fuel [] (rootOf 4) = some o)
    (hne : ¬ (o.summary = .done (.succeeded .unit) ∧ o.out = [.nat 101])) :
    ¬ ReleaseOnFinErrorWith envOf rootOf := by
  intro h
  exact hne ((h (wR (.ok (.pure .unit))) 0 0 4 3 101 (.nat 1) o (w_acq _) (w_emit _) (w_canc _)
    ⟨fuel, [], by simp, hrun⟩).1 rfl)

/-! ## The refutation -/

/-- The observation of the counterexample: `Errored(e)`, no output (the release never ran). -/
def leakObs : Obs := { summary := .done (.errored e5), out := [], refs := [], reports := [] }

theorem mirror_throw_run :
    runObs {} counterMaskModel (mirrorEnv (wR (.error e5)) wRes) 200 [] (mirrorRoot 4) = some leakObs := by
  decide +kernel

/-- **CE-0146**. -/
theorem guaranteeCaseReleasesOnFinError_refuted : ¬ guaranteeCaseReleasesOnFinError :=
  refute_throw _ _ e5 rfl 200 leakObs mirror_throw_run (by simp [leakObs])

/-! ## Checks on the same input -/

/-- Case 1 as a check: `Succeeded(())` and output `[101]`. -/
def okCheck : Option Obs → Bool
  | some o => o.summary == .done (.succeeded .unit) && o.out == [.nat 101]
  | none => false

/-- Case 2 as a check: `Errored(e)` and output `[101]`. -/
def relCheck (e : Err) : Option Obs → Bool
  | some o => o.summary == .done (.errored e) && o.out == [.nat 101]
  | none => false

/-- The mirror meets case 1 on this input. -/
theorem mirror_ret_run :
    okCheck (runObs {} counterMaskModel (mirrorEnv (wR (.ok (.pure .unit))) wRes) 200 [] (mirrorRoot 4)) = true := by
  decide +kernel

/-- Twin T1 in the model: `fin(Succeeded(_)) = Resource.raiseError(e)` (`Res.eval (IO.raiseError e)`;
`Resource.raiseError` is `Resource.eval(F.raiseError(e))`, `Resource.scala:1160-1161`) is caught by
the handler: `Errored(e)` and output `[101]`. -/
theorem mirror_raise_run :
    relCheck e5 (runObs {} counterMaskModel (mirrorEnv (wR (.ok (.eval (.error e5)))) wRes) 200 []
      (mirrorRoot 4)) = true := by
  decide +kernel

/-! ## Fixed twin (not Cats Effect code) -/

/-- The twin's root: `this.guaranteeCase(fin).use_` with `GLam.allocFixed`. -/
def fixedRoot (fin : Nat) : IO := useAllocRoot (.user (GLam.allocFixed (.nat 0) fin).id)

theorem fixed_throw_run :
    relCheck e5 (runObs {} counterMaskModel (mirrorEnv (wR (.error e5)) wRes) 200 [] (fixedRoot 4)) = true := by
  decide +kernel

theorem fixed_ret_run :
    okCheck (runObs {} counterMaskModel (mirrorEnv (wR (.ok (.pure .unit))) wRes) 200 [] (fixedRoot 4)) = true := by
  decide +kernel

/-! ## Wrong functions: the statement rejects each -/

/-- A `guaranteeCase` that always raises error `77`. -/
def errRoot (_ : Nat) : IO := .error { code := 77 }
/-- A `guaranteeCase` that always cancels. -/
def cancelRoot (_ : Nat) : IO := .canceled
/-- A `guaranteeCase` that never calls `fin`: `this.use_`. -/
def skipRoot (_ : Nat) : IO := useAllocRoot (.make 0 0)

theorem wrong_err : ¬ ReleaseOnFinErrorWith mirrorEnv errRoot := by
  refine refute_ret _ _ 200
    { summary := .done (.errored { code := 77 }), out := [], refs := [], reports := [] } ?_ (by simp)
  decide +kernel

theorem wrong_cancel : ¬ ReleaseOnFinErrorWith mirrorEnv cancelRoot := by
  refine refute_ret _ _ 200
    { summary := .done .canceled, out := [], refs := [], reports := [] } ?_ (by simp)
  decide +kernel

/-- The skipping implementation succeeds (and releases) on the throwing input. -/
theorem wrong_skip : ¬ ReleaseOnFinErrorWith mirrorEnv skipRoot := by
  refine refute_throw _ _ e5 rfl 200
    { summary := .done (.succeeded .unit), out := [.nat 101], refs := [], reports := [] } ?_ (by simp)
  decide +kernel

end CatsEffectInLean.Proofs.Phase8.ResourceGuaranteeCase
