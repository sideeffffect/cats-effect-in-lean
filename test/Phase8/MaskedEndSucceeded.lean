import CatsEffectInLean.Model.EnumP

/-!
# Candidate (b) of Phase 8 track E: a masked `canceled` ends the fiber `Succeeded` (not a bug)

IOSuite at v3.7.1 (`tests/shared/src/test/scala/cats/effect/IOSuite.scala:1307-1312`, "uncancelable
canceled with finalizer within fiber should not block") asserts that
`IO.uncancelable(_ => IO.canceled.onCancel(IO.unit))` completes as `Outcome.succeeded(IO.unit)`,
and `:1192-1195` asserts that a following `flatMap` makes it self-cancel. Deliberate
(`wiki/cats-effect/semantics.md`). The model gives the same exact outcome sets (all schedules).
Run: `lake env lean test/Phase8/MaskedEndSucceeded.lean` (a few seconds).
-/

namespace Phase8.MaskedEndSucceeded

open CatsEffectInLean.Model

def cR : Nat → UserResult
  | 1 => { out := .prog (.onCancel .canceled (.pure .unit)) }
  | 2 => { out := .prog (.pure .unit) }
  | _ => { out := .throw { code := 0 } }

def cu : UserEnv where
  call id _ _ := cR (id / 2)

/-- `IO.uncancelable(_ => IO.canceled.onCancel(IO.unit))`. -/
def masked : IO := .uncancelable (.user 2)

def sums {M : Type} [DecidableEq M] (m : MaskModel M) (p : IO) : Option (List Summary) :=
  (outcomesPList {} m cu 2000 p).map (·.map (·.summary))

#guard sums counterMaskModel masked == some [.done (.succeeded .unit)]
-- the spec mask model agrees (masks are not involved)
#guard sums specMaskModel masked == some [.done (.succeeded .unit)]
-- `.flatMap(_ => IO.unit)`: the cancel is observed after the region
#guard sums counterMaskModel (.flatMap masked (.user 4)) == some [.done .canceled]

end Phase8.MaskedEndSucceeded
