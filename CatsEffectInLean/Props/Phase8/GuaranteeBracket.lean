import CatsEffectInLean.Props.Phase8.GuaranteeCaseBracket

/-!
# `io.guarantee(f) <-> IO.unit.bracket(_ => io)(_ => f)` (Phase 8, batch 8.8, track N3)

Source (c), a Scaladoc sentence read in context: the Scaladoc of `IO#guarantee`
(`core/shared/src/main/scala/cats/effect/IO.scala:476-494`, v3.7.1) says "This equivalence always
holds:"

```scala
io.guarantee(f) <-> IO.unit.bracket(_ => io)(_ => f)
```

(`IO.scala:490`, Scaladoc `:476-494`). The two sides have different bodies: `IO#guarantee` (`:496-501`) is one
`uncancelable` region `poll(this).onCancel(finalizer).onError(finalizer.reportError)
.flatTap(_ => finalizer)`; `IO#bracket` (`:338-339`) is `bracketCase(use)((a, _) => release(a))`,
and `bracketCase` (`:370-371`) is `IO.bracketFull(_ => this)(use)(release)` (`:1826-1830`): an
outer `uncancelable` region around `acquire`, then `IO.defer(poll(use(a)))` inside
`IO#guaranteeCase` (`:523-530`). The twin of track N (`core.IO.guaranteeCase.unitBracketCase`,
`Props/Phase8/GuaranteeCaseBracket.lean`) states the `guaranteeCase` sentence; this file states the
`guarantee` sentence. Difference: here the finalizer is an `IO` value (`fin = ioOf fs`), and the
release is the user function `_ => f`.

Model: `Model/Bracket.lean` (`guaranteeIO`, `bracketIO`). `<->` is `EqvP` (all schedules with
preemption at any run-loop iteration; no outside cancel; `Model/Outcomes.lean`).

## Statement

`guaranteeIsUnitBracket`: for every user environment that runs the mirror's closures
(`LibEnv`), every program `io = ioOf s`, every finalizer `f = ioOf fs`, with `use = _ => io` and
`rel = _ => f` (`IOI.Lam.constProg`) and `IO.unit = ioOf u`: if the user code is well formed
(decision 27: `WellFormed` of `io`, of `f` and of the left side; `use`, `rel` are user closures
that code with no handle can name, `UserFnOK`, decision 58), the two sides have the same `EqvP`
outcome sets (result, emitted values, final `Ref` cells, reports). As for the track N twin,
`WellFormed` of the right side as a root program is never true (the library closure `_ => this`),
so it is not a hypothesis.
-/

namespace CatsEffectInLean.Props.Phase8.GuaranteeBracket

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Bracket
open CatsEffectInLean.Props.Phase6.Bracket (IOEqv)
open CatsEffectInLean.Props.Phase8.GuaranteeCaseBracket (UserFnOK)

/-- The Scaladoc equivalence `IO.scala:490` (module doc). -/
def guaranteeIsUnitBracket : Prop :=
  ∀ (env : UserEnv) (ioOf : Val → IO) (s fs u : Val) (use rel : Nat),
    LibEnv env ioOf →
    ioOf u = .pure .unit →
    IOI.Lam.constProg env use (ioOf s) →
    IOI.Lam.constProg env rel (ioOf fs) →
    WellFormed lib [] env (ioOf s) →
    WellFormed lib [] env (ioOf fs) →
    WellFormed lib [] env (guaranteeIO (.ext s) (.ext fs)) →
    UserFnOK use → UserFnOK rel →
    IOEqv env (guaranteeIO (.ext s) (.ext fs)) (bracketIO (.ext u) use rel)

end CatsEffectInLean.Props.Phase8.GuaranteeBracket
