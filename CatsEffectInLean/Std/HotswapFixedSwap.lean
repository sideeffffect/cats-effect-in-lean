import CatsEffectInLean.Std.Hotswap

/-!
# `Hotswap#swap`: fixed twin of CE-0149 (variant 51; not Cats Effect code; Phase 8, track N10)

`HS` = `std/shared/src/main/scala/cats/effect/std/Hotswap.scala`, `NH` =
`std/shared/src/main/scala/cats/effect/std/NonEmptyHotswap.scala`, at `v3.7.1` unless a line says
`v3.6.4`.

CE-0149: since 3.7.0 `Hotswap.create` implements `swap` as two lock sections,
`nes.swap(next.map(_.some)) *> get.use(_.get.pure[F])` (`HS:109-113`). Up to v3.6.4, `swap` was
one lock section that returned its own `r` (`HS:131-139` at `v3.6.4`):

```scala
override def swap(next: Resource[F, R]): F[R] =
  F.uncancelable { poll =>
    poll(next.allocated).flatMap {
      case (r, fin) =>
        exclusive.mapK(poll).onCancel(Resource.eval(fin)).surround {
          swapFinalizer(Acquired(r, fin)).as(r)
        }
    }
  }
```

Variant `vFixedSwap = 51` is this `swap` on the state of v3.7.1 (`Hotswap.create` keeps an
`Option[R]` in a `NonEmptyHotswap`, so the installed value is `Some(r)`, as `next.map(_.some)` of
`HS:112` gives it):

```scala
F.uncancelable { poll =>
  poll(next.map(_.some).allocated).flatMap {
    case (Some(r), fin) =>
      exclusive.mapK(poll).onCancel(Resource.eval(fin)).surround {
        swapFinalizer(Acquired(Some(r), fin)).as(r)    // NH:140-150 swapFinalizer
      }
  }
}
```

Everything else is the variant-0 mirror; `Std/Hotswap.lean` is not changed (so no heavy module
that imports it needs a rebuild). A variant-51 object runs `get`, `getOpt`, `clear`, the factory
and the finalizer as variant 0 (`getMode 51 = 0`, `clearIO` and `thenGet` use variant 0 for
`v ≠ 16, 50`, `finSel`, `fmModify` test only `3`, `4`, `8`). The environment `fixEnv e` runs the
method `swap` of a variant-51 `Hotswap` object (`HL.hobj s st 51`) as `fixedHswapIO`, and the
closures `FL` below; every other closure as `e` does. User code calls an object method as a
continuation (`callObj`: `flatMap(pure(arg))(obj)`), so the call reaches the top-level
environment. A nested call of an `FL` closure (the `use` function of `bracketFull`, called inside
`Bracket.call`) goes down the dispatcher to the user environment, so the statement environment
wraps the user environment with `fixEnv` too.

Closures `FL`: namespace `ns = 165` (decision 101: namespaces 165–169 for track N10).
-/

namespace CatsEffectInLean.Std.HotswapFixedSwap

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Std.Hotswap

/-- The fixed twin of CE-0149. -/
def vFixedSwap : Nat := 51

/-- The namespace of the closures of this file. -/
def ns : Nat := 165

/-- Closures of the fixed `swap` (not Cats Effect code). -/
inductive FL where
  /-- `poll => poll(next.map(_.some).allocated).flatMap { ... }` (`HS:133-134` at `v3.6.4`). -/
  | swapBody (s st : Nat) (next : Val)
  /-- `{ case (Some(r), fin) => exclusive.mapK(poll).onCancel(Resource.eval(fin)).surround(...) }`
  (`HS:135-137` at `v3.6.4`). -/
  | swapK (s st m p : Nat)
  /-- `{ case (a, _) => onOutput(a) }` of `surround` with `onOutput = _ =>
  swapFinalizer(Acquired(Some(r), fin)).as(r)` (`HS:137` at `v3.6.4`). -/
  | useAs (st : Nat) (acq x : Val)
  deriving DecidableEq, Repr

def FL.toVal : FL → Val
  | .swapBody s st next => cloVal ns 0 [.fn s, .ref st, next]
  | .swapK s st m p => cloVal ns 1 [.fn s, .ref st, .poll m p]
  | .useAs st acq x => cloVal ns 2 [.ref st, acq, x]

def FL.ofFields : Nat → List Val → Option FL
  | 0, [.fn s, .ref st, next] => some (.swapBody s st next)
  | 1, [.fn s, .ref st, .poll m p] => some (.swapK s st m p)
  | 2, [.ref st, acq, x] => some (.useAs st acq x)
  | _, _ => none

/-- The closure id (odd: a library closure). -/
def FL.id (l : FL) : Nat := 2 * valToNat l.toVal + 1
def FL.fn (l : FL) : Fn := .user l.id

def FL.ofId? (id : Nat) : Option FL :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == ns then FL.ofFields tag fs else none
    | none => none
  else none

/-- The fixed `swap(next)` of a `Hotswap` (`HS:131-139` at `v3.6.4`, on the `Option` state). -/
def fixedHswapIO (s st : Nat) (next : Val) : IO := .uncancelable (FL.swapBody s st next).fn

private def prog (p : IO) : UserResult := { out := .prog p }
private def illTyped : UserResult := { out := .throw illErr }

/-- Run closure `l` on `arg`. -/
def FL.call (l : FL) (arg : Val) : UserResult :=
  match l with
  | .swapBody s st next =>
    match arg with
    -- `poll(next.map(_.some).allocated).flatMap { ... }`
    | .poll m p => prog (.flatMap (IO.applyPoll (ResourceUse.allocatedIO (someRes next)) m p) (FL.swapK s st m p).fn)
    | _ => illTyped
  | .swapK s st m p =>
    match arg with
    -- `exclusive.mapK(poll).onCancel(Resource.eval(fin)).surround { ... }` (as `guardedSurroundIO`,
    -- with the `use` function `useAs`)
    | .pair (.some r) fin =>
      prog (Bracket.bracketFullIO (HL.ocAcq s m p fin).id (FL.useAs st (.pair (.some r) fin) r).id HL.relK.id)
    | _ => illTyped
  -- `swapFinalizer(Acquired(Some(r), fin)).as(r)`: `swapFinalizer` = `HD.swapFin st acq 0`
  -- (`state.flatModify`, `uncancelable(_ => flatten(modify(f)))`), `.as(r)` = `map(_ => r)`
  | .useAs st acq x => prog (.map (.uncancelable (HL.fmBody st acq 0).fn) (Bracket.BLam.asK x).fn)

/-- The method `swap` of a variant-51 `Hotswap` object, and the `FL` closures. -/
def fixCall? (id : Nat) (arg : Val) : Option UserResult :=
  match FL.ofId? id with
  | some l => some (l.call arg)
  | none =>
    match HL.ofId? id, arg with
    | some (.hobj s st v), .pair (.nat 0) res =>
      if v == vFixedSwap then some (prog (fixedHswapIO s st res)) else none
    | _, _ => none

/-- Environment `e` with the fixed twin for variant-51 objects. -/
def fixEnv (e : UserEnv) : UserEnv where
  call id arg refs := (fixCall? id arg).getD (e.call id arg refs)
  callV id arg v := (fixCall? id arg).getD (e.callV id arg v)

end CatsEffectInLean.Std.HotswapFixedSwap
