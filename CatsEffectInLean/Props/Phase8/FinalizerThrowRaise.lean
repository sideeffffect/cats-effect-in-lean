import CatsEffectInLean.Props.Phase8.GuaranteeCaseBracket

/-!
# `IO#guaranteeCase`: the finalizer error is reported, the source error stays, also for a throw (Phase 8, track N10)

Source (a), Cats Effect disagreeing with itself (review batch 32 N4, review batch 34 N5; track N8
N4). `IO.scala` = `core/shared/src/main/scala/cats/effect/IO.scala` at `v3.7.1`.

```scala
def guaranteeCase(finalizer: OutcomeIO[A @uncheckedVariance] => IO[Unit]): IO[A] =  // IO.scala:523-530
  IO.uncancelable { poll =>
    val finalized = poll(this).onCancel(finalizer(Outcome.canceled))
    val onError: PartialFunction[Throwable, IO[Unit]] = {
      case e => finalizer(Outcome.errored(e)).reportError
    }
    finalized.onError(onError).flatTap { (a: A) => finalizer(Outcome.succeeded(IO.pure(a))) }
  }
```

Two promises of Cats Effect meet here:

* `IO` treats a user function that throws like one that returns `IO.raiseError` (the run loop
  catches the throw: `IOSuite.scala:269-274` "catch exceptions thrown in flatMap functions",
  `:276-283` in `handleErrorWith` functions, `:186-200` in `redeem` functions).
* When the source fails with `E1` and the finalizer fails with `E2`, `IO#guaranteeCase` keeps `E1`
  and reports `E2` (`.reportError`, `IO.scala:527`, `:967-972`; commits `40a7dde791` "Add
  reportError helper ...: if the onError callback raises any error, We'll report that error and
  then re-raise the original error" and `4764d05e48` "Use reportError when applicable",
  2024-08-22).

`finalizer(Outcome.errored(e))` is called in the `onError` handler, before `.reportError` exists.
A finalizer function that throws `E2` leaves the handler with the throw: the run loop makes `E2`
the new error, `E1` is lost and `E2` is not reported. A finalizer that returns `raiseError(E2)`
keeps `E1` and reports `E2`.

## Statement

`finalizerErrorKeepsPrimary`: for every user environment that runs the mirror's closures
(`LibEnv`), every source `io = ioOf s = IO.raiseError(e1)` with a non-fatal `e1`, and every
finalizer function `k` whose call on `Outcome.errored(e1)` fails with a non-fatal error `t`, in
either form (`FailsWith`: it throws `t`, or it returns `IO.raiseError(t)`; no effects), and whose
call on `Outcome.canceled` returns a program: if the user code is well formed (decision 27), every
outcome of `io.guaranteeCase(k)` (`outcomesP`, all schedules with preemption) is `Errored(e1)`, and
`t` is among the reported errors.

Hypotheses:

* `ioOf s = IO.raiseError(e1)`: the case that the `onError` handler serves (the source fails).
* `FailsWith`: the two forms of one failure (the twin). No effects: the effects of the call are not
  the point; the call is made once in both forms.
* `k` on `Outcome.canceled` returns a program: `finalizer(Outcome.canceled)` is called eagerly
  when the region starts (`IO.scala:525`), so a throw there fails every call, also with a
  successful source (track N5 row A4, a different class, not filed). The source here never cancels.

Satisfiable: the raise form (`Proofs/Phase8/FinalizerThrowRaise.lean`, `raise_outcomes`).
Wrong functions: the kernel default `MonadCancel#guaranteeCase` (`K/MonadCancel.scala:365-372`,
`Bracket.defaultGuaranteeCaseIO`, `handleError(fin(...))(_ => ())`) swallows `t` without a report;
a `guaranteeCase` that never runs the finalizer reports nothing; one that lets the finalizer error
replace `e1` gives `Errored(t)`. Each breaks the statement.
-/

namespace CatsEffectInLean.Props.Phase8.FinalizerThrowRaise

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Bracket

/-- The call of `k` on `Outcome.errored(e1)` fails with `t`: it throws `t`, or it returns
`IO.raiseError(t)`; no effects. -/
def FailsWith (env : UserEnv) (k : Nat) (e1 t : Err) : Prop :=
  ∀ v : View,
    env.callV k (.ocErrored e1) v = { out := .throw t } ∨
    env.callV k (.ocErrored e1) v = { out := .prog (.error t) }

/-- The eager call `finalizer(Outcome.canceled)` returns a program. -/
def CanceledProg (env : UserEnv) (k : Nat) : Prop :=
  ∀ v : View, ∃ p : IO, (env.callV k .ocCanceled v).out = .prog p

/-- The statement (module doc). -/
def finalizerErrorKeepsPrimary : Prop :=
  ∀ (env : UserEnv) (ioOf : Val → IO) (s : Val) (k : Nat) (e1 t : Err),
    LibEnv env ioOf →
    ioOf s = .error e1 → e1.isNonFatal = true → t.isNonFatal = true →
    FailsWith env k e1 t → CanceledProg env k →
    WellFormed lib [] env (ioOf s) →
    WellFormed lib [] env (guaranteeCaseIO (.ext s) k) →
    ∀ o, outcomesP {} counterMaskModel env (guaranteeCaseIO (.ext s) k) o →
      o.summary = .done (.errored e1) ∧ t ∈ o.reports

end CatsEffectInLean.Props.Phase8.FinalizerThrowRaise
