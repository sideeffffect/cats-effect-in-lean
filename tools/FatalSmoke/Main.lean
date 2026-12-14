import CatsEffectInLean.Proofs.Calibration.FatalRaise

/-!
# `fatalsmoke`: search of `core.SyncIO.runLoop.Error.fatalTwin.nonFatal` over error codes (Phase 8 batch 8.2, track G)

`raiseErrorTwinNonFatal` (`Props/Calibration/FatalRaise.lean`) quantifies over every error `e`
with `e.isNonFatal`: every code with kind `nonFatal` or `interrupted`. The kernel proof
`Proofs.Calibration.FatalRaise.v371_nonFatal` covers code 0 only (a free code cannot be decided).
This tool evaluates, for each code in a range and both non-fatal kinds, the hypotheses of
`StepCheck.stepIdentity_of_check` that `v371_nonFatal` checks with `decide +kernel` (the `SyncIO`
rest for fuel `< 7` and `7 + m`, `m < 64`, the closed direct and stepped state sets, their
claims, the two witness runs). If all hold for a code, the same proof term proves the statement
for that code.

Wrong function (sensitivity): the same checks for kind `fatal` (CE-0004) must fail: v3.7.1
throws a fatal error out of `SyncIO`, so the direct and stepped observations differ (the stepped
set has no `Succeeded(1)` claim).

    lake exe fatalsmoke [codes] [base]
-/

open CatsEffectInLean.Model
open CatsEffectInLean.Model.SyncStepObs
open CatsEffectInLean.Props.Calibration
open CatsEffectInLean.Proofs.Calibration.StepCheck
open CatsEffectInLean.Proofs.Calibration.FatalRaise

namespace FatalSmoke

def o1 : Obs := (.done (.succeeded (.nat 1)), [], [])

/-- The checks of `v371_nonFatal` for error `e`. -/
def checks (e : Err) : Bool :=
  (List.range 64).all (fun m => match R e (m + 7) with
    | .ok (p, h) => p == .pure (.nat 1) && h == h1
    | .error _ => false) &&
  (List.range 7).all (fun k => restClaims (R e k) == false) &&
  (reachD e).contains (Solo.init counterMaskModel (raiseHandled e) []) &&
  closed handlerEnv (reachD e) && claimsAre (reachD e) o1 &&
  reachPure.contains (rootOn counterMaskModel (.pure (.nat 1)) h1) &&
  closed handlerEnv reachPure && claimsAre reachPure o1 &&
  (let d := directObs handlerEnv (raiseHandled e) [] (steps (List.replicate 5 true))
   isClaim d.1 && eraseObs d == o1) &&
  (let s := obsOfRest handlerEnv [] (.ok (.pure (.nat 1), h1)) (steps (List.replicate 3 true))
   isClaim s.1 && eraseObs s == o1)

end FatalSmoke

open FatalSmoke in
def main (args : List String) : IO UInt32 := do
  let n := (args.getD 0 "1000").toNat!
  let b := (args.getD 1 "0").toNat!
  let out (m : String) : IO Unit := do IO.println m; (← IO.getStdout).flush
  out s!"fatalsmoke codes {n} base {b}"
  let mut fail := 0
  let mut fatalPass := 0
  for c in [b:b+n] do
    for k in [ErrKind.nonFatal, ErrKind.interrupted] do
      if !checks { code := c, kind := k } then
        fail := fail + 1
        if fail ≤ 5 then out s!"check fails: code {c} kind {repr k}"
    if checks { code := c, kind := .fatal } then fatalPass := fatalPass + 1
  out s!"non-fatal codes x 2 kinds: {2 * n} checked, {fail} fail"
  out s!"wrong function (kind fatal, CE-0004): {n} checked, {fatalPass} pass (0 expected)"
  let sens := fatalPass == 0
  unless sens do out "SENSITIVITY FAILED: a fatal error passed the checks"
  out (if fail == 0 then "OK: the proof shape of v371_nonFatal holds for every code checked" else s!"FOUND: {fail}")
  return (if fail == 0 then (if sens then 0 else 2) else 1)
