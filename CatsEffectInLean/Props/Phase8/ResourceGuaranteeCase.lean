import CatsEffectInLean.Model.ResourceGuarantee
import CatsEffectInLean.Props.Phase8.ResourceThrow

/-!
# `Resource#guaranteeCase` releases the acquired resource when `fin` fails on `Succeeded`
(Phase 8, batch 8.11, track N6)

`Resource.scala` below is `kernel/shared/src/main/scala/cats/effect/kernel/Resource.scala` at
Cats Effect v3.7.1; `IO.scala` is `core/shared/src/main/scala/cats/effect/IO.scala`.

Sources, in the order of `AGENTS.md` (Properties):

* (a) Cats Effect disagreeing with itself. `Resource#guaranteeCase` (`Resource.scala:593-608`)
  has a handler for exactly this case: when the finalizer for `Succeeded` fails, it releases the
  acquired resource with `ExitCase.Errored(e)` and raises `e` (`:599-601`). It catches the
  failure when `fin` returns `Resource.raiseError(e)` (`reproducers/CE-0146`, twin T1), not when
  `fin` throws. The kernel default `MonadCancel#guaranteeCase` (`MonadCancel.scala:365-372`, the
  derived twin) calls `fin` inside `flatTap`, and releases when `allocatedCase` defers the user
  call (series/3.7.x with PR #4630; twin T2).
* (b) Undisputed invariant: a resource that `Resource.make` acquired is released exactly once
  when the program that holds it fails (`use` Scaladoc, `Resource.scala:198-199`: "The resource
  is released as soon as the resulting `F[B]` is completed, whether normally or as a raised
  error"). `use_` is `use(_ => F.unit)`.

At v3.7.1 the `Succeeded` case evaluates `fin(...).use_` as the receiver of `.handleErrorWith`
(`:599`). A throw of `fin` leaves the `flatTap` function of `IO#guaranteeCase` (`IO.scala:529`)
before the handler exists: the `Allocate` of `applyFull` fails, `bracketFull` of `use` has no
resource to release, and the resource that `allocatedCase` acquired is lost
(`Model/ResourceGuarantee.lean`).

## Statement

The resource is `Resource.make(acquire)(release).guaranteeCase(fin)` (`gcRes`, with `this` the
`Res` code `0` = `Res.make a rl`). The root is `use_` of it (`useAllocRoot`; `useAllocRoot_eq`
shows that it is the `use_` mirror). For every `REnv` and every run of the replay scheduler
(`outcomes`: every fuel and every `pick` list), if

* the acquire is `IO.pure(v)` and `release(v)` is `IO.delay(g)` with `g` emitting `t`
  (`EmitRelease`, as in the CE-0145 statement), and
* `fin(Canceled)` is `Resource.unit` (`Resource.pure(())`),

then

1. if `fin(Succeeded(_))` is `Resource.unit`, the run ends `Succeeded(())` with output `[t]`
   (the release ran once, after `use_`);
2. if `fin(Succeeded(_))` throws a non-fatal error `e`, the run ends `Errored(e)` with output
   `[t]` (the release ran once).

`fin(Canceled)` is called when `IO#guaranteeCase` builds its program (`IO.scala:525`), on every
run. A `fin` that throws there makes every run fail before the acquire (track N5 audit, X3: not
filed). The hypothesis keeps the input in the class where only `Succeeded` matters. The pure
acquire and the emitting release make the observation exact (as for CE-0145).

`ReleaseOnFinErrorWith envOf rootOf` is the statement for any implementation:
`rootOf fin` is the root (`use_` of `this.guaranteeCase(fin)` with `this` = code `0`) and
`envOf r this` the user environment. The registered property uses the mirror.
-/

namespace CatsEffectInLean.Props.Phase8.ResourceGuaranteeCase

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Resource
open CatsEffectInLean.Model.ResourceUse
open CatsEffectInLean.Model.ResourceGuarantee
open CatsEffectInLean.Props.Phase8.ResourceThrow (EmitRelease)

/-- The user environment of the mirror: `UEnv` with user code `r` and `this` as code `0`. -/
def mirrorEnv (r : REnv) (res : Res) : UserEnv := gEnv { r := r, resOf := fun _ => some res }

/-- The root of the mirror: `this.guaranteeCase(fin).use_` (`Resource.scala:593-608`, `:230`). -/
def mirrorRoot (fin : Nat) : IO := useAllocRoot (.user (GLam.alloc (.nat 0) fin).id)

/-- The statement for an implementation of `guaranteeCase` (module doc). -/
def ReleaseOnFinErrorWith (envOf : REnv → Res → UserEnv) (rootOf : Nat → IO) : Prop :=
  ∀ (r : REnv) (a rl fin g t : Nat) (v : Val) (o : Obs),
    r.acquire a = .pure v →
    EmitRelease r rl v g t →
    r.bind fin .ocCanceled = .ok (.pure .unit) →
    outcomes {} counterMaskModel (envOf r (Res.make a rl)) (rootOf fin) o →
    (r.bind fin (.ocSucceeded v) = .ok (.pure .unit) →
        o.summary = .done (.succeeded .unit) ∧ o.out = [.nat t]) ∧
    (∀ e : Err, e.isNonFatal = true → r.bind fin (.ocSucceeded v) = .error e →
        o.summary = .done (.errored e) ∧ o.out = [.nat t])

/-- `Resource#guaranteeCase` (`Resource.scala:593-608`): when `fin` fails for `Succeeded`, the
acquired resource is released and the error is raised. -/
def guaranteeCaseReleasesOnFinError : Prop := ReleaseOnFinErrorWith mirrorEnv mirrorRoot

end CatsEffectInLean.Props.Phase8.ResourceGuaranteeCase
