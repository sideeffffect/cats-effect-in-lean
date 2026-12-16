import CatsEffectInLean.Model.ResourceUse

/-!
# `Resource#guaranteeCase` (mirror; Phase 8, batch 8.11, track N6, CE-0146)

Cats Effect `v3.7.1`, `F = IO`. `Resource.scala` = `kernel/shared/src/main/scala/cats/effect/kernel/Resource.scala`,
`IO.scala` = `core/shared/src/main/scala/cats/effect/IO.scala`.

```scala
def guaranteeCase(                                                                   // :593-608
    fin: Outcome[Resource[F, *], Throwable, A @uncheckedVariance] => Resource[F, Unit])(
    implicit F: MonadCancel[F, Throwable]): Resource[F, A] =
  Resource.applyFull { poll =>                                                       // :596
    poll(this.allocatedCase).guaranteeCase {                                         // :597
      case Outcome.Succeeded(ft) =>                                                  // :598
        fin(Outcome.Succeeded(Resource.eval(ft.map(_._1)))).use_.handleErrorWith { e =>   // :599
          ft.flatMap(_._2(ExitCase.Errored(e))).handleError(_ => ()) >> F.raiseError(e)    // :600
        }
      case Outcome.Errored(e) =>                                                     // :603
        fin(Outcome.Errored(e)).use_.handleError(_ => ())                            // :604
      case Outcome.Canceled() =>                                                     // :606
        fin(Outcome.Canceled()).use_                                                 // :607
    }
  }
```

With `F = IO` (`IOAsync`): `x.guaranteeCase(pf)` = `IO#guaranteeCase` (`IO.scala:2026-2027`,
`:523-530`, mirror `Bracket.guaranteeCaseIO`): it calls `pf(Outcome.canceled)` when its body runs
(`:525`), `pf(Outcome.errored(e))` in its `onError` (`:526-528`), and
`pf(Outcome.succeeded(IO.pure(a)))` in its `flatTap` (`:529`). `handleErrorWith` =
`HandleErrorWith` (`IO.scala:2045-2046`, `:549-550`); `handleError(f)` =
`handleErrorWith(t => IO.pure(f(t)))` (`IO.scala:2029-2030`, `:532-533`; the Phase 5 closure
`Clo.handleUnit`); `ft.flatMap(k)` = `FlatMap`; `x >> F.raiseError(e)` =
`x.flatMap(_ => IO.raiseError(e))` (`>>` takes its argument by name; `Clo.raiseK`);
`Resource.applyFull(f)` = `Allocate(f)` (`Resource.scala:879-880`); `use_` = `fold(_ => F.unit,
_.apply(_))` (`:230`, mirror `ResourceUse.useUnitIO`).

**The point of this mirror (CE-0146).** In case `Succeeded`, `fin(...)` and `.use_` are
evaluated as the receiver of `.handleErrorWith`, so before the handler exists. If `fin` throws
(or a leading `Pure` chain of its result throws in `use_`), the throw leaves the `flatTap`
function of `IO#guaranteeCase`. The run loop makes it the error of that `flatMap`, but the
handler that releases `ft`'s resource (`_._2(ExitCase.Errored(e))`) is never installed. The
`Allocate` of `applyFull` then fails, so the acquired resource is never released, also under
`use`. A `fin` that returns `Resource.raiseError(e)` is caught by the handler and releases.

## Encoding

* Lambdas are `GLam` closures, `Codec.cloVal` namespace `ns` = 161 (odd ids).
* `this` is a `Res` code (`UEnv.resOf`, as `ResourceUse.allocatedBody`). `fin` is a `Bind`
  function index of `REnv.bind` (a pure Lean function `Val → Except Err Res`, as the `flatMap`
  functions; it returns a `Resource` or throws).
* The argument of `fin` is `Outcome[Resource[F, *], Throwable, A]`. A `Val` cannot hold a
  `Resource`. `Outcome.Succeeded(Resource.eval(ft.map(_._1)))` with `ft = IO.pure((b, rel))`
  (`IO.scala:529`) is `Val.ocSucceeded b`, as `Bracket` encodes `Outcome.succeeded(IO.pure(a))`
  as `Val.ocSucceeded a`. `Errored(e)` is `ocErrored e`, `Canceled()` is `ocCanceled`.
* `ft` itself (the `F[(A, ExitCase => F[Unit])]` of the outcome) is `IO.pure(x)` with `x` the
  pair from `allocatedCase`; the handler holds `x` and rebuilds `IO.pure(x)`.
* `poll(this.allocatedCase)` is the source `GSrc.pollAc res poll` of `IO#guaranteeCase`
  (`Bracket.Src.ext`); the caller's source builder rebuilds it (`srcG`). `this.allocatedCase`
  is evaluated strictly in the `applyFull` lambda (`:597`), so a throw of a `Bind` function there
  is a throw of `GLam.alloc`; the rebuild gives the same program (a pure function).

## Fixed twin (not Cats Effect code)

`GLam.allocFixed`, `GLam.pfFixed`, `GLam.deferUse`: case `Succeeded` is
`(F.unit >> fin(...).use_).handleErrorWith { ... }`, so `fin(...)` and `use_` run inside the
handler (as `MonadCancel#bracketFull` does with `F.unit >> use(a)`, `MonadCancel.scala:451-454`).
-/

namespace CatsEffectInLean.Model.ResourceGuarantee

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Model.Resource
open CatsEffectInLean.Model.ResourceUse

/-- The `Codec.cloVal` namespace of this mirror (track N6: namespaces 161-164). -/
def ns : Nat := 161

/-- The lambdas of this mirror. -/
inductive GLam where
  /-- `poll => poll(this.allocatedCase).guaranteeCase { ... }` (`Resource.scala:596-607`), the
  `Allocate` function of `applyFull`; `res` = code of `this`, `fin` = `Bind` index of `fin`. -/
  | alloc (res : Val) (fin : Nat)
  /-- The pattern-matching function `{ case Outcome.Succeeded(ft) => ...; case Errored(e) => ...;
  case Canceled() => ... }` (`Resource.scala:597-607`), the `finalizer` of `IO#guaranteeCase`. -/
  | pf (fin : Nat)
  /-- `e => ft.flatMap(_._2(ExitCase.Errored(e))).handleError(_ => ()) >> F.raiseError(e)`
  (`Resource.scala:599-601`), `ft = IO.pure(x)`. -/
  | errH (x : Val)
  /-- `_._2(ExitCase.Errored(e))` (`Resource.scala:600`). -/
  | relErrK (e : Err)
  /-- Not Cats Effect code (fixed twin): `alloc` with `pfFixed`. -/
  | allocFixed (res : Val) (fin : Nat)
  /-- Not Cats Effect code (fixed twin): `pf` with case `Succeeded` =
  `(F.unit >> fin(...).use_).handleErrorWith { ... }`. -/
  | pfFixed (fin : Nat)
  /-- Not Cats Effect code (fixed twin): `_ => fin(arg).use_`, the by-name argument of `>>`. -/
  | deferUse (fin : Nat) (arg : Val)
  deriving DecidableEq, Repr

/-- The closure value (`Codec.cloVal`, namespace `ns`). -/
def GLam.toVal : GLam → Val
  | .alloc res fin => cloVal ns 0 [res, .fn fin]
  | .pf fin => cloVal ns 1 [.fn fin]
  | .errH x => cloVal ns 2 [x]
  | .relErrK e => cloVal ns 3 [.err e]
  | .allocFixed res fin => cloVal ns 30 [res, .fn fin]
  | .pfFixed fin => cloVal ns 31 [.fn fin]
  | .deferUse fin arg => cloVal ns 32 [.fn fin, arg]

/-- The inverse of `GLam.toVal` on the tag and the fields. -/
def GLam.ofFields : Nat → List Val → Option GLam
  | 0, [res, .fn fin] => some (.alloc res fin)
  | 1, [.fn fin] => some (.pf fin)
  | 2, [x] => some (.errH x)
  | 3, [.err e] => some (.relErrK e)
  | 30, [res, .fn fin] => some (.allocFixed res fin)
  | 31, [.fn fin] => some (.pfFixed fin)
  | 32, [.fn fin, arg] => some (.deferUse fin arg)
  | _, _ => none

/-- The closure id (odd). -/
def GLam.id (l : GLam) : Nat := 2 * valToNat l.toVal + 1

/-- The closure as a `Fn`. -/
def GLam.fn (l : GLam) : Fn := .user l.id

/-- The closure of an id, if it is one of this mirror. -/
def GLam.ofId? (id : Nat) : Option GLam :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == ns then GLam.ofFields tag fs else none
    | none => none
  else none

/-- Sources of this mirror (namespace `ns`, tag 50): `poll(this.allocatedCase)`. -/
inductive GSrc where
  | pollAc (res : Val) (poll : Val)
  deriving DecidableEq, Repr

def GSrc.toVal : GSrc → Val
  | .pollAc res poll => cloVal ns 50 [res, poll]

def GSrc.ofVal (c : Val) : Option GSrc :=
  match ofCloVal c with
  | some (k, 50, [res, poll]) => if k == ns then some (.pollAc res poll) else none
  | _ => none

/-- `this.guaranteeCase(fin)` (`Resource.scala:593-608`) as a `Res`: `Resource.applyFull(...)` =
`Allocate` with the `Allocate` function `GLam.alloc`. -/
def gcRes (res : Val) (fin : Nat) : Res := .allocate (.user (GLam.alloc res fin).id)

/-- Not Cats Effect code: the fixed twin of `gcRes`. -/
def gcResFixed (res : Val) (fin : Nat) : Res := .allocate (.user (GLam.allocFixed res fin).id)

/-! ## The closures -/

private def retG (v : Val) (es : List UserEffect := []) : UserResult := { effects := es, out := .ret v }
private def progG (p : IO) : UserResult := { out := .prog p }
private def throwG (e : Err) : UserResult := { out := .throw e }

/-- `poll(io)` with a `Poll` value (`IO.applyPoll`). -/
def pollOf (io : IO) : Val → Except Err IO
  | .poll m s => .ok (IO.applyPoll io m s)
  | _ => .error illTyped

/-- The rebuild of a source `GSrc.pollAc`: `poll(this.allocatedCase)`. -/
def srcG (U : UEnv) : GSrc → IO
  | .pollAc res poll =>
    match U.resOf res with
    | some r =>
      match allocatedCase U.rx r with
      | .ok io =>
        match pollOf io poll with
        | .ok p => p
        | .error e => .error e
      | .error e => .error e
    | none => .error illTyped

/-- `fin(arg).use_`: the call of `fin` (a throw is a throw of the caller), then `use_`
(`ResourceUse.useUnitIO`: `fold` runs `loop` now, so a `Bind` function of a leading `Pure`
chain runs now too). -/
def finUse (U : UEnv) (fin : Nat) (arg : Val) (v : View) : List UserEffect × Except Err IO :=
  match U.rx.bind fin arg with
  | .ok res => useUnitIO U (fun _ _ _ => { out := .throw illTyped }) res v
  | .error e => ([], .error e)

/-- `poll(this.allocatedCase).guaranteeCase(k)`, built in the `applyFull` lambda: the receiver
`this.allocatedCase` first (strict), then `IO#guaranteeCase`. -/
def allocBody (U : UEnv) (res : Val) (k : Nat) (arg : Val) : UserResult :=
  match U.resOf res with
  | some r =>
    match allocatedCase U.rx r with
    | .ok io =>
      match pollOf io arg with
      | .ok _ => progG (Bracket.guaranteeCaseIO (.ext (GSrc.pollAc res arg).toVal) k)
      | .error e => throwG e
    | .error e => throwG e
  | none => throwG illTyped

/-- The pattern-matching function `pf` (`Resource.scala:597-607`) applied to an outcome. -/
def pfCall (U : UEnv) (fin : Nat) (arg : Val) (v : View) : UserResult :=
  match arg with
  -- `case Outcome.Succeeded(ft) => fin(Outcome.Succeeded(Resource.eval(ft.map(_._1)))).use_
  --   .handleErrorWith { e => ... }` (`:598-601`): receiver first, the handler after it
  | .ocSucceeded x =>
    match x with
    | .pair b _ =>
      match finUse U fin (.ocSucceeded b) v with
      | (es, .ok p) => { effects := es, out := .prog (.handleErrorWith p (GLam.errH x).fn) }
      | (es, .error e) => { effects := es, out := .throw e }
    | _ => throwG illTyped
  -- `case Outcome.Errored(e) => fin(Outcome.Errored(e)).use_.handleError(_ => ())` (`:603-604`)
  | .ocErrored e =>
    match finUse U fin (.ocErrored e) v with
    | (es, .ok p) => { effects := es, out := .prog (.handleErrorWith p (cloFn .handleUnit)) }
    | (es, .error e') => { effects := es, out := .throw e' }
  -- `case Outcome.Canceled() => fin(Outcome.Canceled()).use_` (`:606-607`)
  | .ocCanceled =>
    match finUse U fin .ocCanceled v with
    | (es, .ok p) => { effects := es, out := .prog p }
    | (es, .error e) => { effects := es, out := .throw e }
  | _ => throwG illTyped

/-- Run closure `l` on `arg` with view `v`. -/
def call (U : UEnv) (l : GLam) (arg : Val) (v : View) : UserResult :=
  match l with
  | .alloc res fin => allocBody U res (GLam.pf fin).id arg
  | .allocFixed res fin => allocBody U res (GLam.pfFixed fin).id arg
  | .pf fin => pfCall U fin arg v
  -- `e => ft.flatMap(_._2(ExitCase.Errored(e))).handleError(_ => ()) >> F.raiseError(e)`
  | .errH x =>
    match arg with
    | .err e =>
      progG (.flatMap (.handleErrorWith (.flatMap (.pure x) (GLam.relErrK e).fn) (cloFn .handleUnit))
        (cloFn (.raiseK e)))
    | _ => throwG illTyped
  -- `_._2(ExitCase.Errored(e))`: apply the release function value of the pair
  | .relErrK e =>
    match arg with
    | .pair _ relV =>
      match RelFn.ofVal relV with
      | some rel =>
        let (es, p) := applyRelX U.rx v rel (exitErrored e)
        match p with
        | .ok p => { effects := es, out := .prog p }
        | .error e' => { effects := es, out := .throw e' }
      | none => throwG illTyped
    | _ => throwG illTyped
  -- not Cats Effect code: case `Succeeded` = `(F.unit >> fin(...).use_).handleErrorWith { ... }`
  | .pfFixed fin =>
    match arg with
    | .ocSucceeded x =>
      match x with
      | .pair b _ =>
        progG (.handleErrorWith (.flatMap (.pure .unit) (GLam.deferUse fin (.ocSucceeded b)).fn)
          (GLam.errH x).fn)
      | _ => throwG illTyped
    | _ => pfCall U fin arg v
  | .deferUse fin a =>
    match finUse U fin a v with
    | (es, .ok p) => { effects := es, out := .prog p }
    | (es, .error e) => { effects := es, out := .throw e }

/-! ## Environment of a program that uses this mirror -/

/-- The Phase 5 closures `allocK` and `onErrorH` (`Resource.scala:487-510`) with
`ResourceUse.applyRelX` for `rel(ec)`; all other `Clo` as `Resource.cloCall`. An `Allocate`
function of this mirror returns the release of `poll(this.allocatedCase)`, which is often `rel2`
(`RelFn.guarantee`, `Resource.scala:490`). An outer Phase 5 `allocatedCase` applies it in these two
closures, and `Resource.applyRel` does not mirror `rel2` (fatal `notMirroredCode`). `applyRelX`
mirrors it and agrees with `applyRel` on the other release values. Same Scala lines, same
program shape (no new `IO` node), so the step counts do not change. -/
def cloCallX (r : REnv) (c : Clo) (arg : Val) (v : View) : UserResult :=
  match c with
  | .allocK stack release poll =>
    match arg with
    | .pair b relV =>
      match RelFn.ofVal relV with
      | none => throwR illTyped
      | some rel =>
        -- `val rel2 = (ec: ExitCase) => rel(ec).guarantee(F.unit >> release(ec))` (`:490`)
        let rel2 := RelFn.guarantee rel release
        match stack with
        -- `case Nil => F.pure((b, rel2))` (`:493-505`)
        | [] => { out := .prog (.pure (.pair b rel2.toVal)) }
        -- `case Frame(head, tail) => poll(continue(head(b), tail, rel2))
        --   .onCancel(rel(ExitCase.Canceled))
        --   .onError { case e => rel(ExitCase.Errored(e)).handleError(_ => ()) }` (`:507-510`)
        | head :: tail =>
          match poll with
          | .poll m s =>
            match r.bind head b with
            | .error e => throwR e
            | .ok res =>
              match loop r loopFuel res tail rel2 with
              | .error e => throwR e
              | .ok io =>
                let (es, fin) := applyRelX r v rel exitCanceled
                withEffects es (fin.map fun fin =>
                  .handleErrorWith (.onCancel (IO.applyPoll io m s) fin) (cloFn (.onErrorH rel)))
          | _ => throwR illTyped
    | _ => throwR illTyped
  | .onErrorH rel =>
    match arg with
    | .err t =>
      -- `pf.applyOrElse(t, ...) *> IO.raiseError(t)`, `pf(t) = rel(Errored(t)).handleError(_ => ())`
      let (es, p) := applyRelX r v rel (exitErrored t)
      withEffects es (p.map fun p => .flatMap (.handleErrorWith p (cloFn .handleUnit)) (cloFn (.raiseK t)))
    | _ => throwR illTyped
  | c => cloCall r c arg v

/-- `REnv.user` with this mirror's `Allocate` functions (`GLam.alloc`, `GLam.allocFixed`): the
`Resource` interpreters call an `Allocate` function through `REnv.user` (`Clo.allocBody`,
`ULam.allocFn`). Other ids go to `U.r.user`. -/
def gUser (U : UEnv) : UserEnv where
  call id arg refs :=
    match GLam.ofId? id with
    | some l => call U l arg { refs }
    | none => U.r.user.call id arg refs
  callV id arg v :=
    match GLam.ofId? id with
    | some l => call U l arg v
    | none => U.r.user.callV id arg v

/-- `U` with `gUser`. -/
def gU (U : UEnv) : UEnv := { U with r := { U.r with user := gUser U } }

/-- Program-level calls that `ResourceUse.uDisp` passes on: this mirror's closures, then the
program's user code. -/
def gUc (U : UEnv) (id : Nat) (arg : Val) (v : View) : UserResult :=
  match GLam.ofId? id with
  | some l => call U l arg v
  | none => (gU U).userCall id arg v

/-- Sources: this mirror's `GSrc`, then `ResourceUse.srcU`. -/
def gSrc (U : UEnv) (c : Val) : IO :=
  match GSrc.ofVal c with
  | some s => srcG U s
  | none => srcU (gU U) c

/-- All closures (as `ResourceUse.resDisp`, with this mirror's closures and sources). -/
def gDisp (U : UEnv) (id : Nat) (arg : Val) (v : View) : UserResult :=
  match Bracket.BLam.ofId? id with
  | some l => Bracket.call (uDisp (gU U) (gUc U)) (gSrc U) l arg v
  | none =>
    match (if (ULam.ofId? id).isNone && (Race.ofId? id).isNone && isLibId id then (cloOfId id).bind Clo.ofVal else none) with
    | some c => cloCallX (gU U).rx c arg v
    | none => uDisp (gU U) (gUc U) id arg v

/-- The `UserEnv` of a program that uses this mirror. -/
def gEnv (U : UEnv) : UserEnv where
  call id arg refs := gDisp U id arg { refs }
  callV := gDisp U

/-- `r.use_` for an `Allocate` `r` (`Resource.scala:230`, `fold` case `Allocate`, `:173-183`):
`F.bracketFull(resource)(use)(release)`. -/
def useAllocRoot (a : AllocFn) : IO :=
  Bracket.bracketFullIO (ULam.allocFn a).id (ULam.foldUse [] OnOut.unitFn.toVal OnRel.apply.toVal).id
    (ULam.foldRel OnRel.apply.toVal).id

theorem useAllocRoot_eq (U : UEnv) (uc : Nat → Val → View → UserResult) (a : AllocFn) (v : View) :
    useUnitIO U uc (.allocate a) v = ([], .ok (useAllocRoot a)) := by
  simp [useUnitIO, foldIO, useAllocRoot, loopFuel, foldLoop]

end CatsEffectInLean.Model.ResourceGuarantee
