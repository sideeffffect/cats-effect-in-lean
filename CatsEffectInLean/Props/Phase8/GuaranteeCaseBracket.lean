import CatsEffectInLean.Props.Phase6.Bracket

/-!
# `io.guaranteeCase(f) <-> IO.unit.bracketCase(_ => io)((_, e) => f(e))` (Phase 8, batch 8.6, track N)

Source (c), a Scaladoc sentence read in context: the Scaladoc of `IO#guaranteeCase`
(`core/shared/src/main/scala/cats/effect/IO.scala:503-522`, v3.7.1) states the equivalence

```scala
io.guaranteeCase(f) <-> IO.unit.bracketCase(_ => io)((_, e) => f(e))
```

(`IO.scala:516-518`). The two sides have different bodies: `IO#guaranteeCase` (`:523-530`) is one
`uncancelable` region; `IO#bracketCase` (`:370-371`) is `IO.bracketFull(_ => this)(use)(release)`
(`:1826-1830`), an outer `uncancelable` region around `acquire`, then `IO.defer(poll(use(a)))`
inside a second `guaranteeCase`.

Model: `Model/Bracket.lean` (`guaranteeCaseIO`, `bracketCaseIO`), as the Phase 6 statements of
`Props/Phase6/Bracket.lean`. `<->` is `EqvP` (all schedules with preemption at any run-loop
iteration; no outside cancel, as the other `IO` law statements; `Model/Outcomes.lean`).

## Statement

`guaranteeCaseIsUnitBracketCase`: for every user environment that runs the mirror's closures
(`LibEnv`), every program `io = ioOf s`, every user function `f = k` (arbitrary: it may emit,
raise, or depend on the outcome), with `use = _ => io` (`IOI.Lam.constProg`), `rel` the user
function `(_, e) => f(e)` (`rel` called with `(a, oc)` behaves as `k` called with `oc`) and
`IO.unit = ioOf u`: if the user code is well formed (decision 27), the two sides have the same
`EqvP` outcome sets (result, emitted values, final `Ref` cells, reports).

Well-formedness: `WellFormed` of `io` and of the left side (this also gives the clauses on the
environment), and `use`, `rel` are user closures (even ids) that code with no handle can name
(`UserFnOK`, decision 58). `WellFormed` of the right side as a root program is never true: the
closure `_ => this` of `IO#bracketCase` is a library closure (odd id) that the right side names,
and a library closure is available only to the library (decision 58). The satisfiability witness
found this (`Proofs/Phase8/GuaranteeCaseBracketWitness.lean`).
-/

namespace CatsEffectInLean.Props.Phase8.GuaranteeCaseBracket

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Bracket
open CatsEffectInLean.Props.Phase6.Bracket (IOEqv)

/-- `rel` is `(_, e) => f(e)` with `f = k`: a call of `rel` on `(a, oc)` is a call of `k` on `oc`. -/
def RelIsSnd (env : UserEnv) (rel k : Nat) : Prop :=
  ∀ (a oc : Val) (v : View), env.callV rel (.pair a oc) v = env.callV k oc v

/-- A user closure (even id) whose captured handles code with no handle can name (decision 58,
`WF.fnOK` with no held handle). -/
def UserFnOK (id : Nat) : Prop := id % 2 = 0 ∧ WF.capOK lib (fun _ => false) id = true

/-- The Scaladoc equivalence `IO.scala:516-518` (module doc). -/
def guaranteeCaseIsUnitBracketCase : Prop :=
  ∀ (env : UserEnv) (ioOf : Val → IO) (s u : Val) (k use rel : Nat),
    LibEnv env ioOf →
    ioOf u = .pure .unit →
    IOI.Lam.constProg env use (ioOf s) →
    RelIsSnd env rel k →
    WellFormed lib [] env (ioOf s) →
    WellFormed lib [] env (guaranteeCaseIO (.ext s) k) →
    UserFnOK use → UserFnOK rel →
    IOEqv env (guaranteeCaseIO (.ext s) k) (bracketCaseIO (.ext u) use rel)

end CatsEffectInLean.Props.Phase8.GuaranteeCaseBracket
