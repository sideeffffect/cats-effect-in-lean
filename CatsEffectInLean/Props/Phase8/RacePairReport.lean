import CatsEffectInLean.Model.Outcomes
import CatsEffectInLean.Model.WellFormed

/-!
# `racePair` loser and `start`: report of an unhandled failure (Phase 8, track E)

Phase 8 twin candidate of decision 24 (`raw/project-decisions/2026-11-10-phase0-decisions.md`,
item 24 there): "a failed `racePair` loser is never sent to `reportFailure`, but a failed unjoined
`start` fiber is". Source (a) of `AGENTS.md` (Cats Effect disagreeing with itself).

`IOFiber` at v3.7.1 (`core/shared/src/main/scala/cats/effect/IOFiber.scala`): `done(oc)`
(`:1092-1126`) reports an `Errored` outcome to `currentCtx.reportFailure` when no callback
receives it and `runtime.config.reportUnhandledFiberErrors` is on (`:1099-1103`, default on;
tested by `IOSuite` "report unhandled failure to the execution context"). `start` (`:890-906`)
makes a fiber with no callback: a failure that nobody joins is reported. `racePair` (`:908-950`)
gives both fibers a callback (`setCallback`, `:934-935`) that only feeds the race; after the
winner completes, the loser is a `Fiber` that the caller holds, exactly as after `start`, but its
callback still counts as a receiver, so its failure is never reported, also when nobody joins it.

Model: the `IOFiber` mirror (`Model/Step.lean`, `done`, with the default `Config`,
`reportUnhandledFiberErrors := true`), `counterMaskModel`, all `PChoice` schedules.

## Statement

`racePairLoserReported`: for every user code `env` (`WellFormedIO`), every program `fb` and every
continuation `w` that ignores the fiber handle (user function `k` with `callV k _ _ = prog w`):
if `start(fb) >> w` can report error `e`, then `racePair(IO.unit, fb) >> w` can report `e` too.
(`w` never joins or cancels the handle, so `fb` is unhandled on both sides; in `racePair` the
winner is `IO.unit`, so `fb` is the loser in the schedules where `IO.unit` completes first.)
-/

namespace CatsEffectInLean.Props.Phase8.RacePairReport

open CatsEffectInLean.Model

/-- `start(fb).flatMap(k)`. -/
def startP (fb : IO) (k : Nat) : IO := .flatMap (.start fb) (.user k)

/-- `IO.racePair(IO.unit, fb).flatMap(k)`. -/
def raceP (fb : IO) (k : Nat) : IO := .flatMap (.racePair (.pure .unit) fb) (.user k)

/-- Twin: an unhandled failure of the `racePair` loser can be reported as one of a `start`
fiber can. -/
def racePairLoserReported : Prop :=
  ∀ (env : UserEnv) (fb w : IO) (k : Nat),
    k % 2 = 0 → (∀ a v, env.callV k a v = { out := .prog w }) →
    WellFormedIO env (startP fb k) → WellFormedIO env (raceP fb k) →
    ∀ e, (∃ o, outcomesP {} counterMaskModel env (startP fb k) o ∧ e ∈ o.reports) →
      ∃ o, outcomesP {} counterMaskModel env (raceP fb k) o ∧ e ∈ o.reports

end CatsEffectInLean.Props.Phase8.RacePairReport
