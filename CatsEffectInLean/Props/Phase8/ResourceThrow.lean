import CatsEffectInLean.Model.ResourceUse
import CatsEffectInLean.Model.Outcomes

/-!
# `Resource#allocated` releases the acquired resource when the next `flatMap` function throws
(Phase 8, batch 8.10, track N5)

`Resource.scala` below is `kernel/shared/src/main/scala/cats/effect/kernel/Resource.scala` at
Cats Effect v3.7.1.

Sources, in the order of `AGENTS.md` (Properties):

* (c) Scaladoc of `allocated` (`Resource.scala:533-549`): "If the outer `F` fails or is
  interrupted, `allocated` guarantees that the finalizers will be called. However, if the outer
  `F` succeeds, it's up to the user to ensure the returned `F[Unit]` is called once `A` needs to
  be released."
* (a) Cats Effect disagreeing with itself. The other interpreter of the same `Resource`, `fold`
  (`use`, `Resource.scala:156-196`, `:207-208`), calls `head(a)` inside the `use` function of
  `F.bracketFull`, so the release runs when `head(a)` throws (`reproducers/CE-0145`, twin T1).
  `MonadCancel#bracketFull` says why (`kernel/.../MonadCancel.scala:451-452`): "we need to lazily
  evaluate `use` so that uncaught exceptions are caught within the effect runtime, otherwise
  we'll throw here and the error handler will never be registered". And
  `flatMap(_ => Resource.raiseError(e))` releases (twin T2).

At v3.7.1, `allocatedCase` (`Resource.scala:464-531`, case `Allocate` with a `Frame`,
`:507-510`) evaluates `continue(head(b), tail, rel2)` (so `head(b)`, the user's `flatMap`
function) as the argument of `poll(...)`, before `.onCancel(rel(...))` and `.onError { ... }`
exist. If `head(b)` throws, the exception leaves the lambda of `resource(poll) flatMap { ... }`;
the run loop makes it the error of that `flatMap`, but no handler calls `rel`. In the model
(`Model/Resource.lean`, `cloCall`, `Clo.allocK`) the closure throws before it builds the
handlers. `allocated` (`Resource.scala:550-552`) is `F.uncancelable(poll =>
poll(allocatedCase).map { case (b, fin) => (b, fin(ExitCase.Succeeded)) })`
(`Model/ResourceUse.lean`, `allocatedIO`).

## Statement

The resource is `Resource.make(acquire)(release).flatMap(f)` (`Res.make a rl`, then `Bind` with
the `REnv.bind` function `f`). The root is `allocated` of it. For every `REnv` and every run of
the replay scheduler (`outcomes`: every fuel and every `pick` list), if

* the acquire is `IO.pure(v)` (no effects), and
* `release(v)` is `IO.delay(g)` where user function `g` emits `t` and returns `()` (a pure
  function: the same result for every argument and heap view; `EmitRelease`),

then

1. if `f(v)` returns `Resource.pure(w)`, the run ends `Succeeded((w, fin))` for some `fin`, and
   nothing was emitted (the release did not run: "it's up to the user");
2. if `f(v)` throws a non-fatal error `e`, the run ends `Errored(e)`, and the release ran exactly
   once (the output is `[t]`).

The two cases are the two shapes of a pure `f` (a `REnv.bind` function is a pure Lean function:
it returns a resource or throws). The restriction to a pure acquire and an emitting release only
makes the observation exact; the claim for this input class is the Scaladoc sentence. A fatal
throw of `f` is not in the statement.

`ReleaseOnErrorWith envOf rootOf` is the same statement for any implementation of `allocated`:
`rootOf res` is the root and `envOf r res` the user environment that runs its closures. The
registered property uses the mirror (`mirrorEnv`, `mirrorRoot`: `UEnv` with the resource code
`0`, `allocatedIO`). The parameters are for the wrong-function and fixed-twin checks
(`Proofs/Phase8/ResourceThrow.lean`).
-/

namespace CatsEffectInLean.Props.Phase8.ResourceThrow

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Resource
open CatsEffectInLean.Model.ResourceUse

/-- The user environment of the mirror: `UEnv` with user code `r` and the resource `res` as code
`0` (`UEnv.resOf`). -/
def mirrorEnv (r : REnv) (res : Res) : UserEnv :=
  ({ r := r, resOf := fun _ => some res } : UEnv).toEnv

/-- The root of the mirror: `allocated` of the resource with code `0` (`Resource.scala:550-552`). -/
def mirrorRoot (_ : Res) : IO := allocatedIO (.nat 0)

/-- `release(v)` of `make` is `IO.delay(g)`, and user function `g` emits `t` and returns `()`
for every argument and heap view. -/
def EmitRelease (r : REnv) (rl : Nat) (v : Val) (g t : Nat) : Prop :=
  r.release rl v = .ok (.delay (uid g)) ∧
    ∀ (x : Val) (view : View), r.user.callV g x view = { effects := [.emit (.nat t)], out := .ret .unit }

/-- The statement for an implementation of `allocated` (module doc). -/
def ReleaseOnErrorWith (envOf : REnv → Res → UserEnv) (rootOf : Res → IO) : Prop :=
  ∀ (r : REnv) (a rl f g t : Nat) (v : Val) (o : Obs),
    r.acquire a = .pure v →
    EmitRelease r rl v g t →
    outcomes {} counterMaskModel (envOf r ((Res.make a rl).flatMap f)) (rootOf ((Res.make a rl).flatMap f)) o →
    (∀ w, r.bind f v = .ok (.pure w) →
        (∃ fin, o.summary = .done (.succeeded (.pair w fin))) ∧ o.out = []) ∧
    (∀ e : Err, e.isNonFatal = true → r.bind f v = .error e →
        o.summary = .done (.errored e) ∧ o.out = [.nat t])

/-- `Resource#allocated` (`Resource.scala:533-552`): an error of the `flatMap` function after an
`Allocate` is the error of `allocated`, and the acquired resource is released. -/
def allocatedReleasesOnError : Prop := ReleaseOnErrorWith mirrorEnv mirrorRoot

end CatsEffectInLean.Props.Phase8.ResourceThrow
