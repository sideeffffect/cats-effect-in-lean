import CatsEffectInLean.Model.ResourceUse
import CatsEffectInLean.Model.Semaphore

/-!
# `std.NonEmptyHotswap` and `std.Hotswap` (mirror; Phase 7, track H)

`NH` = `std/shared/src/main/scala/cats/effect/std/NonEmptyHotswap.scala`, `HS` =
`std/shared/src/main/scala/cats/effect/std/Hotswap.scala`, `R` =
`kernel/shared/src/main/scala/cats/effect/kernel/Resource.scala`, `S` =
`std/shared/src/main/scala/cats/effect/std/Semaphore.scala`, `IO.scala` =
`core/shared/src/main/scala/cats/effect/IO.scala`, `SyncRef.scala` =
`kernel/jvm-native/src/main/scala/cats/effect/kernel/SyncRef.scala`, all at `v3.7.1`.

```scala
def apply[F[_], R](initial: Resource[F, R])(implicit F: Concurrent[F])          // NH:88-153
    : Resource[F, NonEmptyHotswap[F, R]] =
  Resource.eval(Semaphore[F](Long.MaxValue)).flatMap { semaphore =>
    case class Acquired(r: R, fin: F[Unit]) extends State; case object Finalized extends State
    def initialize: F[Ref[F, State]] =
      F.uncancelable { poll =>
        poll(initial.allocated).flatMap { case (r, fin) =>
          exclusive.mapK(poll).onCancel(Resource.eval(fin)).surround { F.ref(Acquired(r, fin)) } } }
    def finalize(state: Ref[F, State]): F[Unit] =
      state.getAndSet(Finalized).flatMap {
        case Acquired(_, finalizer) => exclusive.surround(finalizer)
        case Finalized => raise("NonEmptyHotswap already finalized") }
    def exclusive: Resource[F, Unit] =
      Resource.makeFull[F, Unit](poll => poll(semaphore.acquireN(Long.MaxValue)))(_ =>
        semaphore.releaseN(Long.MaxValue))
    Resource.make(initialize)(finalize).map { state => new NonEmptyHotswap[F, R] {
      def swap(next: Resource[F, R]): F[Unit] =
        F.uncancelable { poll =>
          poll(next.allocated).flatMap { case (r, fin) =>
            exclusive.mapK(poll).onCancel(Resource.eval(fin)).surround {
              swapFinalizer(Acquired(r, fin)) } } }
      def get: Resource[F, R] =
        Resource.makeFull[F, R] { poll =>
          poll(semaphore.acquire) *> // acquire shared lock
            state.get.flatMap {
              case Acquired(r, _) => F.pure(r)
              case _ => raise("Hotswap already finalized") }
        }(_ => semaphore.release)
      private def swapFinalizer(next: State): F[Unit] =
        state.flatModify {
          case Acquired(_, fin) => next -> fin
          case Finalized =>
            val fin = next match { case Acquired(_, fin) => fin; case _ => F.unit }
            Finalized -> (fin *> raise[Unit]("Cannot swap after finalization")) } } } }
def empty[F[_], R](implicit F: Concurrent[F]) = apply[F, Option[R]](Resource.pure(none))  // NH:158-159
def getOpt: Resource[F, Option[R]] =                                                       // NH:172-178
  Resource.applyFull[F, Option[R]] { poll =>
    poll(hs.get.allocatedCase).flatMap {
      case (None, fin) => fin(Succeeded) *> F.pure((None, _ => F.unit))
      case (r, fin) => F.pure((r, fin)) } }
def clear: F[Unit] = hs.swap(Resource.pure(none))                                          // NH:180
// Hotswap (deprecated since 3.7.0)
def apply[F[_]: Concurrent, R](initial: Resource[F, R]) =                                  // HS:98-99
  create[F, R].evalMap(hotswap => hotswap.swap(initial).tupleLeft(hotswap))
def create[F[_], R](implicit F: Concurrent[F]): Resource[F, Hotswap[F, R]] =               // HS:106-119
  NonEmptyHotswap.empty[F, R].map { nes => new Hotswap[F, R] {
    def swap(next: Resource[F, R]): F[R] = nes.swap(next.map(_.some)) *> get.use(_.get.pure[F])
    def get: Resource[F, Option[R]] = nes.getOpt
    def clear: F[Unit] = nes.clear } }
```

## Operations with `F = IO` (`Concurrent[IO]` = `IO.asyncForIO`, `IOAsync`)

* `F.uncancelable` = `Uncancelable`; `poll(fa)` = `UnmaskRunLoop` (`IO.applyPoll`); `flatMap`/`map`
  = `FlatMap`/`Map`; `F.pure` = `Pure`; `F.unit` = `Pure(())`; `raise` = `F.raiseError` = `Error`;
  `onCancel` = `OnCancel` (`IO.scala:2059-2060`). `*>` (cats `Apply` syntax) = `F.productR` =
  `IO#productR` = `flatMap(_ => that)`, `that` built first (`IO.scala:2081-2082`, `:903-904`).
  `tupleLeft(b)` = cats `Functor#tupleLeft` = `map(fa)(a => (b, a))` (not overridden by `IOAsync`).
* `F.ref(a)` = `IO(Ref.unsafe(a))` (`IO.scala:2161`, `:1822`): one `Delay`. `state.get` =
  `F.delay(ar.get)` (`SyncRef.scala:30`); `getAndSet(a)` = `F.delay(ar.getAndSet(a))`
  (`SyncRef.scala:34`); `modify` = `F.delay(spin)` (`SyncRef.scala:86-95`; one model step is
  atomic); `flatModify(f)` = `F.uncancelable(_ => F.flatten(modify(f)))` (`kernel/.../Ref.scala:123-124`);
  `F.flatten` = `flatMap(ffa)(fa => fa)`.
* `Semaphore[F](n)`, `acquireN`, `releaseN`, `acquire` = `acquireN(1)` (`S:76`), `release` =
  `releaseN(1)` (`S:103`): the track S mirror (`Model/Semaphore.lean`, `newIO`, `acquireNIO`,
  `releaseNIO`). `Long.MaxValue` = `maxPermits`. The model permits are `Nat`: a `Long` overflow
  of `permits + n` would need more than `Long.MaxValue` permits in total, which no reachable state
  has (all `releaseN` calls give back what was taken).
* `r.allocated` of a user resource: the track Res mirror (`ResourceUse.allocatedIO`). Its `fin`
  is a source code (`USrc`), rebuilt by `ioOf`.
* The `Resource` values of this file are folded by hand, as `Resource#fold`/`allocatedCase` do
  it (`R:156-196`, `:464-531`):
  - `Resource.makeFull(acq)(rel)` = `applyFull(poll => acq(poll).map(a => (a, _ => rel(a))))`
    (`R:942-944`); `Resource.make(acq)(rel)` = `applyFull(_ => acq.map(a => a -> rel(a)).map {
    case (a, rel) => (a, _ => rel) })` (`R:900-902`, `:826-832`, `:849-850`).
  - `x.mapK(poll)` of an `Allocate(resource)` = `applyFull(gpoll => gpoll(poll(F.uncancelable(fpoll
    => resource(fpoll)))).map { case (a, release) => a -> (r => poll(release(r))) })` (`R:404-416`).
  - `x.onCancel(fin)` = `applyFull(poll => poll(x.allocatedCase).onCancel(fin.use_))` (`R:590-591`);
    `Resource.eval(fin).use_` = `fin.flatMap(a => continue(Resource.pure(a), Nil))` = `fin.flatMap(_
    => F.unit)` (`R:192-193`, `:230`).
  - `allocatedCase` of an `Allocate(resource)` with an empty stack = `F.uncancelable(poll =>
    resource(poll).flatMap { case (b, rel) => F.pure((b, rel2)) })`, `rel2 = ec =>
    rel(ec).guarantee(F.unit >> release(ec))`, `release = _ => F.unit` (`R:485-500`, `:530`).
    `guarantee` = `IO#guarantee` (track G mirror `Bracket.guaranteeIO`).
  - `x.surround(gb)` = `use(_ => gb)` (`R:572-573`); `use(f)` of an `Allocate(resource)` with an
    empty stack = `F.bracketFull(resource) { case (a, _) => f(a) } { case ((_, release), outcome)
    => release(ExitCase.fromOutcome(outcome)) }` (`R:173-184`, `:207-208`; track G mirror
    `Bracket.bracketFullIO`).
  - The `Hotswap` resource itself: `Resource.eval(sem).flatMap(fsA)` with `fsA(sem) =
    Resource.make(initialize)(finalize).map(mapF)`; `create` adds `.map(mapH)`, `Hotswap.apply`
    adds `.evalMap(...)` (`R:558-559`). Its `use(f)` is `sem.flatMap(a => continue(...))` (`Eval`),
    then `F.bracketFull(makeResource)(useK)(relK)`; the `Pure` frames run inside `useK` (`R:186-191`).

## Encoding

* Closures `HL` (namespace `ns = 100`), descriptors `HD` (IO values held as values, namespace
  `effNs = 101`), resource codes `HR` (namespace 101, tags 20-21).
* A hotswap object is a reference (`Val.fn`) to `HL.obj s st v` (`NonEmptyHotswap`) or
  `HL.hobj s st v` (`Hotswap`): `s` = the semaphore object id (`Semaphore.semId`), `st` = the state
  `Ref`. User code that holds the object cannot reach the semaphore or the state (decision 58).
  Methods (argument): `pair (nat 0) res` = `swap(res)`, `pair (nat 1) (fn f)` = `get.use(f)`,
  `pair (nat 2) (fn f)` = `getOpt.use(f)` (`NonEmptyHotswap` only), `nat 3` = `clear`.
* `State`: `Acquired(r, fin)` = `pair r fin` (`fin` a source code), `Finalized` = `none`.
* Function values made here (`_ => rel`, `r => poll(release(r))`, `rel2`) are `Val.fn` of
  `HL.constF`, `HL.pollRel`, `HL.rel2`; `appIO` applies them structurally (`ExitCase` argument).
* Errors: `IllegalStateException` (`NH:111-112`) with the three messages, codes `10000001`
  ("NonEmptyHotswap already finalized"), `10000002` ("Hotswap already finalized"), `10000003`
  ("Cannot swap after finalization"); `NoSuchElementException` of `None.get` (`HS:112`), `10000004`.
  Code scheme `ns * 100000 + k` with `ns = 100` (decision 68: namespaces ≥ 100 work, `Nat`).

## Variants (not Cats Effect code, `v ≠ 0`)

Decision 63 battery: factory (`use` of every kind) `1` raises, `2` hangs, `3` the final
finalizer drops the release, `4` it releases twice; `swap` `5` raises, `6` hangs, `7` drops (returns
at once), `8` releases the old resource twice; `get.use` `9` raises, `10` hangs, `11` drops the lock
(no permit), `12` takes the lock twice (two permits, gives back one); `clear` `13`-`16` (as
`swap`); `getOpt.use` (also `Hotswap#get`) `17`-`20` (as `get`). `50` is the fixed twin
(decision 39, CE-0100): `get`/`getOpt` give the permit back when the state is `Finalized`.
-/

namespace CatsEffectInLean.Std.Hotswap

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec

/-- The namespace of the closures (track H, Phase 7: namespaces 100..109). -/
def ns : Nat := 100
/-- The namespace of the descriptors and resource codes. -/
def effNs : Nat := 101

/-- `Long.MaxValue`. -/
def maxPermits : Nat := 9223372036854775807

/-- `IllegalStateException("NonEmptyHotswap already finalized")` (`NH:108`). -/
def iseFinalized : Err := { code := 10000001 }
/-- `IllegalStateException("Hotswap already finalized")` (`NH:136`). -/
def iseGet : Err := { code := 10000002 }
/-- `IllegalStateException("Cannot swap after finalization")` (`NH:149`). -/
def iseSwap : Err := { code := 10000003 }
/-- `NoSuchElementException("None.get")` of `_.get` (`HS:112`): `NonFatal`. -/
def nseErr : Err := { code := 10000004 }
/-- An argument of the wrong shape: impossible in a well-typed Scala program. -/
def illErr : Err := { code := 999999, kind := .fatal }
/-- The error of the battery variants that raise (not Cats Effect code). -/
def battErr : Err := { code := 10000010 }

/-! ## Descriptors and resource codes -/

/-- An `IO` value held as a value. -/
inductive HD where
  /-- `semaphore.releaseN(Long.MaxValue)` (`NH:116`). -/
  | relMax (s : Nat)
  /-- `semaphore.release` (`NH:138`). -/
  | rel1 (s : Nat)
  /-- `F.unit`. -/
  | unit
  /-- `F.unit >> release(ec)` with `release = _ => F.unit` (`R:490`, `:530`). -/
  | unitThenUnit
  /-- `finalize(state)` (`NH:105-109`). -/
  | finalize (s st v : Nat)
  /-- `F.ref(Acquired(r, fin))` (`NH:100`). -/
  | newRefAcq (acq : Val)
  /-- `swapFinalizer(Acquired(r, fin))` (`NH:140-150`). -/
  | swapFin (st : Nat) (acq : Val) (v : Nat)
  /-- `fin *> raise[Unit]("Cannot swap after finalization")` (`NH:149`). -/
  | finRaise (fin : Val)
  /-- `f(ec)` of a function value made here. -/
  | app (f ec : Val)
  /-- Not Cats Effect code (variants 4, 8): `fin *> fin`. -/
  | twice (fin : Val)
  deriving DecidableEq, Repr

def HD.toVal : HD → Val
  | .relMax s => cloVal effNs 0 [.fn s]
  | .rel1 s => cloVal effNs 1 [.fn s]
  | .unit => cloVal effNs 2 []
  | .unitThenUnit => cloVal effNs 3 []
  | .finalize s st v => cloVal effNs 4 [.fn s, .ref st, .nat v]
  | .newRefAcq acq => cloVal effNs 5 [acq]
  | .swapFin st acq v => cloVal effNs 6 [.ref st, acq, .nat v]
  | .finRaise fin => cloVal effNs 7 [fin]
  | .app f ec => cloVal effNs 8 [f, ec]
  | .twice fin => cloVal effNs 9 [fin]

def HD.ofVal? (c : Val) : Option HD :=
  match ofCloVal c with
  | some (k, tag, fs) =>
    if k != effNs then none else
    match tag, fs with
    | 0, [.fn s] => some (.relMax s)
    | 1, [.fn s] => some (.rel1 s)
    | 2, [] => some .unit
    | 3, [] => some .unitThenUnit
    | 4, [.fn s, .ref st, .nat v] => some (.finalize s st v)
    | 5, [acq] => some (.newRefAcq acq)
    | 6, [.ref st, acq, .nat v] => some (.swapFin st acq v)
    | 7, [fin] => some (.finRaise fin)
    | 8, [f, ec] => some (.app f ec)
    | 9, [fin] => some (.twice fin)
    | _, _ => none
  | none => none

/-- `Resource.pure(none)` (`NH:159`, `:180`). -/
def pureNoneRes : Val := cloVal effNs 20 []
/-- `next.map(_.some)` (`HS:112`) of the resource with code `c`. -/
def someRes (c : Val) : Val := cloVal effNs 21 [c]

/-! ## Closures -/

inductive HL where
  /-- `semaphore => ...` of `Resource.eval(Semaphore(Long.MaxValue)).flatMap` with the fold of
  `use(f)` (`NH:90`, `R:192-193`); `kind`: `0` `NonEmptyHotswap.apply(init)`, `1` `empty`,
  `2` `Hotswap.create`, `3` `Hotswap.apply(init)`. -/
  | semK (kind v : Nat) (init : Val) (f : Nat)
  /-- `_ => resource` of `Resource.make(initialize)(finalize)` (`NH:118`, `R:849-850`). -/
  | mkAcq (s : Nat) (init : Val) (v : Nat)
  /-- `a => a -> release(a)` of `make` (`R:902`). -/
  | makePair (s v : Nat)
  /-- `{ case (a, release) => (a, (_: ExitCase) => release) }` of `apply` (`R:830`). -/
  | applyPair
  /-- `{ case (a, _) => continue(head(a), tail) }` of the fold, `head` = `.map(mapF)` (`R:175-179`). -/
  | useK (s kind v : Nat) (init : Val) (f : Nat)
  /-- `{ case ((_, release), outcome) => release(ExitCase.fromOutcome(outcome)) }` (`R:181-183`, `:208`). -/
  | relK
  /-- `a => (hotswap, a)` of `tupleLeft` (`HS:99`). -/
  | tupleLeft (h : Val)
  /-- `a => continue(Resource.pure(a), Nil)` of the `Eval` of `evalMap` = `f(a)` (`R:192-193`). -/
  | evalOut (f : Nat)
  /-- `poll => poll(initial.allocated).flatMap { ... }` (`NH:96-102`). -/
  | initBody (s : Nat) (init : Val)
  /-- `{ case (r, fin) => exclusive.mapK(poll).onCancel(...).surround(F.ref(...)) }` (`NH:98-101`). -/
  | initK (s m p : Nat)
  /-- `poll2 => poll2(x.allocatedCase).onCancel(Resource.eval(fin).use_)` of `onCancel` (`R:590-591`). -/
  | ocAcq (s m p : Nat) (fin : Val)
  /-- `poll3 => resource(poll3).flatMap { case (b, rel) => F.pure((b, rel2)) }` of
  `allocatedCase` of `exclusive.mapK(poll)` (`R:485-500`). -/
  | xbBody (s m p : Nat)
  /-- `fpoll => acquire(fpoll).map(a => (a, _ => release(a)))` of `exclusive` (`R:942-944`, `NH:115`). -/
  | exclRA (s : Nat)
  /-- `a => (a, _ => semaphore.releaseN(Long.MaxValue))` (`R:944`, `NH:116`). -/
  | exclPair (s : Nat)
  /-- `{ case (a, release) => a -> ((r: ExitCase) => f(release(r))) }` of `mapK` (`R:411-414`). -/
  | mkB (m p : Nat)
  /-- `{ case (b, rel) => F.pure((b, rel2)) }` (`R:487-500`, empty stack). -/
  | rel2K
  /-- `{ case (a, _) => onOutput(a) }` with `onOutput = _ => gb` of `surround`; `d` = code of `gb`. -/
  | constUse (d : Val)
  /-- `_ => F.unit` (`use_` output, `R:230`). -/
  | unitK
  /-- The thunk of `state.getAndSet(Finalized)` (`NH:106`). -/
  | getAndSet (st : Nat)
  /-- `{ case Acquired(_, finalizer) => exclusive.surround(finalizer); case Finalized => raise }` (`NH:106-109`). -/
  | finSel (s v : Nat)
  /-- `poll => poll(next.allocated).flatMap { ... }` of `swap` (`NH:122-128`). -/
  | swapBody (s st : Nat) (next : Val) (v : Nat)
  /-- `{ case (r, fin) => exclusive.mapK(poll).onCancel(...).surround(swapFinalizer(...)) }` (`NH:124-127`). -/
  | swapK (s st m p v : Nat)
  /-- `_ => F.flatten(modify(f))` of `flatModify` (`Ref.scala:124`). -/
  | fmBody (st : Nat) (acq : Val) (v : Nat)
  /-- The thunk of `modify(f)` with `f` of `NH:141-150`. -/
  | fmModify (st : Nat) (acq : Val) (v : Nat)
  /-- `fa => fa` of `flatten`. -/
  | flattenK
  /-- `_ => raise(...)` of `*>` (`NH:149`). -/
  | raiseK (e : Err)
  /-- `poll => (poll(semaphore.acquire) *> state.get.flatMap {...}).map(a => (a, _ => release))`
  of `get` (`NH:132-138`, `R:942-944`); `g`: `0` v3.7.1, `1` no lock, `2` lock twice, `3` fixed twin. -/
  | getAcq (s st g : Nat)
  /-- `_ => state.get.flatMap {...}` of `*>` (`NH:133-137`). -/
  | getThen (s st g : Nat)
  /-- The thunk of `state.get` (`SyncRef.scala:30`). -/
  | stGet (st : Nat)
  /-- `{ case Acquired(r, _) => F.pure(r); case _ => raise(...) }` (`NH:134-137`); `g = 3`: the
  fixed twin gives the permit back first. -/
  | getSel (s g : Nat)
  /-- `a => (a, _ => semaphore.release)` (`R:944`, `NH:138`). -/
  | getPair (s g : Nat)
  /-- `{ case (a, _) => f(a) }`: `onOutput = f` of `use` (`R:175-177`). -/
  | useF (f : Nat)
  /-- `poll => poll(hs.get.allocatedCase).flatMap {...}` of `getOpt` (`NH:173-178`). -/
  | goAcq (s st g : Nat)
  /-- `poll => resource(poll).flatMap(rel2K)` of `hs.get.allocatedCase` (`R:485-500`). -/
  | gacBody (s st g : Nat)
  /-- `{ case (None, fin) => fin(Succeeded) *> F.pure((None, _ => F.unit)); case (r, fin) => F.pure((r, fin)) }` (`NH:174-177`). -/
  | optSel
  /-- `_ => that` of `*>` with `that = F.pure(x)` (`NH:175`). -/
  | constPure (x : Val)
  /-- `_ => get.use(_.get.pure[F])` of `*>` (`HS:112`). -/
  | thenGet (s st v : Nat)
  /-- `_.get.pure[F]` (`HS:112`). -/
  | optGet
  /-- The thunk of `IO(Ref.unsafe(x))` (`IO.scala:1822`). -/
  | newRef (x : Val)
  /-- `a => Resource.pure(Some(a))` of `next.map(_.some)` (`R:396-397`, `HS:112`): a `Bind` function. -/
  | someK
  /-- The `NonEmptyHotswap` object (`NH:119-151`). -/
  | obj (s st v : Nat)
  /-- The `Hotswap` object (`HS:108-118`). -/
  | hobj (s st v : Nat)
  /-- `_ => d` (`(_: ExitCase) => release` of `make`, `_ => release(a)` of `makeFull`, `_ => F.unit`). -/
  | constF (d : Val)
  /-- `r => poll(f(r))` of `mapK` (`R:413`). -/
  | pollRel (f : Val) (m p : Nat)
  /-- `rel2 = ec => f(ec).guarantee(F.unit >> release(ec))` (`R:490`). -/
  | rel2 (f : Val)
  deriving DecidableEq, Repr

def HL.toVal : HL → Val
  | .semK kind v init f => cloVal ns 0 [.nat kind, .nat v, init, .fn f]
  | .mkAcq s init v => cloVal ns 1 [.fn s, init, .nat v]
  | .makePair s v => cloVal ns 2 [.fn s, .nat v]
  | .applyPair => cloVal ns 3 []
  | .useK s kind v init f => cloVal ns 4 [.fn s, .nat kind, .nat v, init, .fn f]
  | .relK => cloVal ns 5 []
  | .tupleLeft h => cloVal ns 6 [h]
  | .evalOut f => cloVal ns 7 [.fn f]
  | .initBody s init => cloVal ns 8 [.fn s, init]
  | .initK s m p => cloVal ns 9 [.fn s, .poll m p]
  | .ocAcq s m p fin => cloVal ns 10 [.fn s, .poll m p, fin]
  | .xbBody s m p => cloVal ns 11 [.fn s, .poll m p]
  | .exclRA s => cloVal ns 12 [.fn s]
  | .exclPair s => cloVal ns 13 [.fn s]
  | .mkB m p => cloVal ns 14 [.poll m p]
  | .rel2K => cloVal ns 15 []
  | .constUse d => cloVal ns 16 [d]
  | .unitK => cloVal ns 17 []
  | .getAndSet st => cloVal ns 18 [.ref st]
  | .finSel s v => cloVal ns 19 [.fn s, .nat v]
  | .swapBody s st next v => cloVal ns 20 [.fn s, .ref st, next, .nat v]
  | .swapK s st m p v => cloVal ns 21 [.fn s, .ref st, .poll m p, .nat v]
  | .fmBody st acq v => cloVal ns 22 [.ref st, acq, .nat v]
  | .fmModify st acq v => cloVal ns 23 [.ref st, acq, .nat v]
  | .flattenK => cloVal ns 24 []
  | .raiseK e => cloVal ns 25 [.err e]
  | .getAcq s st g => cloVal ns 26 [.fn s, .ref st, .nat g]
  | .getThen s st g => cloVal ns 27 [.fn s, .ref st, .nat g]
  | .stGet st => cloVal ns 28 [.ref st]
  | .getSel s g => cloVal ns 29 [.fn s, .nat g]
  | .getPair s g => cloVal ns 30 [.fn s, .nat g]
  | .useF f => cloVal ns 31 [.fn f]
  | .goAcq s st g => cloVal ns 32 [.fn s, .ref st, .nat g]
  | .gacBody s st g => cloVal ns 33 [.fn s, .ref st, .nat g]
  | .optSel => cloVal ns 34 []
  | .constPure x => cloVal ns 35 [x]
  | .thenGet s st v => cloVal ns 36 [.fn s, .ref st, .nat v]
  | .optGet => cloVal ns 37 []
  | .newRef x => cloVal ns 38 [x]
  | .someK => cloVal ns 39 []
  | .obj s st v => cloVal ns 40 [.fn s, .ref st, .nat v]
  | .hobj s st v => cloVal ns 41 [.fn s, .ref st, .nat v]
  | .constF d => cloVal ns 42 [d]
  | .pollRel f m p => cloVal ns 43 [f, .poll m p]
  | .rel2 f => cloVal ns 44 [f]

def HL.ofFields : Nat → List Val → Option HL
  | 0, [.nat kind, .nat v, init, .fn f] => some (.semK kind v init f)
  | 1, [.fn s, init, .nat v] => some (.mkAcq s init v)
  | 2, [.fn s, .nat v] => some (.makePair s v)
  | 3, [] => some .applyPair
  | 4, [.fn s, .nat kind, .nat v, init, .fn f] => some (.useK s kind v init f)
  | 5, [] => some .relK
  | 6, [h] => some (.tupleLeft h)
  | 7, [.fn f] => some (.evalOut f)
  | 8, [.fn s, init] => some (.initBody s init)
  | 9, [.fn s, .poll m p] => some (.initK s m p)
  | 10, [.fn s, .poll m p, fin] => some (.ocAcq s m p fin)
  | 11, [.fn s, .poll m p] => some (.xbBody s m p)
  | 12, [.fn s] => some (.exclRA s)
  | 13, [.fn s] => some (.exclPair s)
  | 14, [.poll m p] => some (.mkB m p)
  | 15, [] => some .rel2K
  | 16, [d] => some (.constUse d)
  | 17, [] => some .unitK
  | 18, [.ref st] => some (.getAndSet st)
  | 19, [.fn s, .nat v] => some (.finSel s v)
  | 20, [.fn s, .ref st, next, .nat v] => some (.swapBody s st next v)
  | 21, [.fn s, .ref st, .poll m p, .nat v] => some (.swapK s st m p v)
  | 22, [.ref st, acq, .nat v] => some (.fmBody st acq v)
  | 23, [.ref st, acq, .nat v] => some (.fmModify st acq v)
  | 24, [] => some .flattenK
  | 25, [.err e] => some (.raiseK e)
  | 26, [.fn s, .ref st, .nat g] => some (.getAcq s st g)
  | 27, [.fn s, .ref st, .nat g] => some (.getThen s st g)
  | 28, [.ref st] => some (.stGet st)
  | 29, [.fn s, .nat g] => some (.getSel s g)
  | 30, [.fn s, .nat g] => some (.getPair s g)
  | 31, [.fn f] => some (.useF f)
  | 32, [.fn s, .ref st, .nat g] => some (.goAcq s st g)
  | 33, [.fn s, .ref st, .nat g] => some (.gacBody s st g)
  | 34, [] => some .optSel
  | 35, [x] => some (.constPure x)
  | 36, [.fn s, .ref st, .nat v] => some (.thenGet s st v)
  | 37, [] => some .optGet
  | 38, [x] => some (.newRef x)
  | 39, [] => some .someK
  | 40, [.fn s, .ref st, .nat v] => some (.obj s st v)
  | 41, [.fn s, .ref st, .nat v] => some (.hobj s st v)
  | 42, [d] => some (.constF d)
  | 43, [f, .poll m p] => some (.pollRel f m p)
  | 44, [f] => some (.rel2 f)
  | _, _ => none

/-- The closure id (odd: a library closure). -/
def HL.id (l : HL) : Nat := 2 * valToNat l.toVal + 1
def HL.fn (l : HL) : Fn := .user l.id
/-- The closure as a function value. -/
def HL.v (l : HL) : Val := .fn l.id

def HL.ofId? (id : Nat) : Option HL :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == ns then HL.ofFields tag fs else none
    | none => none
  else none

/-! ## Builders -/

/-- A program that never returns (battery variants only). -/
def neverIO : IO := Timeout.neverIO

/-- The `get` mode of a variant: `0` v3.7.1, `1` no lock, `2` lock twice, `3` fixed twin. -/
def getMode (v : Nat) (opt : Bool) : Nat :=
  if v == 50 then 3
  else if v == (if opt then 19 else 11) then 1
  else if v == (if opt then 20 else 12) then 2
  else 0

/-- `exclusive.surround(gb)` (`NH:107`, `R:572-573`); `d` = code of `gb`. -/
def exclSurroundIO (s : Nat) (d : Val) : IO :=
  Bracket.bracketFullIO (HL.exclRA s).id (HL.constUse d).id HL.relK.id

/-- `exclusive.mapK(poll).onCancel(Resource.eval(fin)).surround(gb)` (`NH:99`, `:125`). -/
def guardedSurroundIO (s m p : Nat) (fin d : Val) : IO :=
  Bracket.bracketFullIO (HL.ocAcq s m p fin).id (HL.constUse d).id HL.relK.id

/-- `initialize` (`NH:95-103`). -/
def initIO (s : Nat) (init : Val) : IO := .uncancelable (HL.initBody s init).fn

/-- `finalize(state)` (`NH:105-109`). -/
def finalizeIO (s st v : Nat) : IO := .flatMap (.delay (HL.getAndSet st).fn) (HL.finSel s v).fn

/-- `swap(next)` of `NonEmptyHotswap` (`NH:121-129`); variants 5-7 replace it. -/
def swapIO (s st : Nat) (next : Val) (v : Nat) : IO :=
  if v == 5 then .error battErr
  else if v == 6 then neverIO
  else if v == 7 then .pure .unit
  else .uncancelable (HL.swapBody s st next v).fn

/-- `clear` = `hs.swap(Resource.pure(none))` (`NH:180`); variants 13-16. -/
def clearIO (s st v : Nat) : IO :=
  if v == 13 then .error battErr
  else if v == 14 then neverIO
  else if v == 15 then .pure .unit
  else swapIO s st pureNoneRes (if v == 16 then 8 else if v == 50 then 50 else 0)

/-- `get.use(f)` (`NH:131-138`, `R:173-184`); variants 9-12. -/
def getUseIO (s st f v : Nat) : IO :=
  if v == 9 then .error battErr
  else if v == 10 then neverIO
  else Bracket.bracketFullIO (HL.getAcq s st (getMode v false)).id (HL.useF f).id HL.relK.id

/-- `getOpt.use(f)` (`NH:172-178`); variants 17-20. -/
def getOptUseIO (s st f v : Nat) : IO :=
  if v == 17 then .error battErr
  else if v == 18 then neverIO
  else Bracket.bracketFullIO (HL.goAcq s st (getMode v true)).id (HL.useF f).id HL.relK.id

/-- `swap(next)` of `Hotswap` (`HS:109-113`): `nes.swap(next.map(_.some)) *> get.use(_.get.pure[F])`. -/
def hswapIO (s st : Nat) (next : Val) (v : Nat) : IO :=
  .flatMap (swapIO s st (someRes next) v) (HL.thenGet s st v).fn

/-- The `use(f)` of a hotswap factory (`kind` as `HL.semK`): `Resource.eval(sem).flatMap(...)`
folded (`R:192-193`). Variants 1-2 replace it. -/
def useIO (kind v : Nat) (init : Val) (f : Nat) : IO :=
  if v == 1 then .error battErr
  else if v == 2 then neverIO
  else .flatMap (Semaphore.newIO maxPermits) (HL.semK kind v init f).fn

/-- The `NonEmptyHotswap` value. -/
def neVal (s st v : Nat) : Val := (HL.obj s st v).v
/-- The `Hotswap` value. -/
def hsVal (s st v : Nat) : Val := (HL.hobj s st v).v

/-- The object of a value: `(isHotswap, s, st, v)`. -/
def objOf? : Val → Option (Bool × Nat × Nat × Nat)
  | .fn id =>
    match HL.ofId? id with
    | some (.obj s st v) => some (false, s, st, v)
    | some (.hobj s st v) => some (true, s, st, v)
    | _ => none
  | _ => none

/-- A method call on an object. -/
def methodIO (h : Bool) (s st v : Nat) : Val → Option IO
  | .pair (.nat 0) res => some (if h then hswapIO s st res v else swapIO s st res v)
  | .pair (.nat 1) (.fn f) => some (if h then getOptUseIO s st f v else getUseIO s st f v)
  | .pair (.nat 2) (.fn f) => if h then none else some (getOptUseIO s st f v)
  | .nat 3 => some (clearIO s st v)
  | _ => none

/-- Apply a function value made here to `ec` (structural, as Scala runs the lambda body). -/
def appIO (ioOf : Val → IO) : (fuel : Nat) → Val → Val → IO
  | 0, _, _ => .error illErr
  | n + 1, f, ec =>
    match f with
    | .fn id =>
      match HL.ofId? id with
      | some (.constF d) => descIO ioOf n d
      -- `poll(f(r))`
      | some (.pollRel g m p) => IO.applyPoll (appIO ioOf n g ec) m p
      -- `f(ec).guarantee(F.unit >> release(ec))`
      | some (.rel2 g) => Bracket.guaranteeIO (.ext (HD.app g ec).toVal) (.ext HD.unitThenUnit.toVal)
      | _ => .error illErr
    | _ => .error illErr
where
  /-- The program of a code: a descriptor of this file, else `ioOf` (user `fin` codes). -/
  descIO (ioOf : Val → IO) : Nat → Val → IO
  | 0, _ => .error illErr
  | n + 1, c =>
    match HD.ofVal? c with
    | some .unit => .pure .unit
    | some (.relMax s) => Semaphore.releaseNIO s maxPermits
    | some (.rel1 s) => Semaphore.releaseNIO s 1
    | some .unitThenUnit => .flatMap (.pure .unit) HL.unitK.fn
    | some (.finalize s st v) => finalizeIO s st v
    | some (.newRefAcq acq) => .delay (HL.newRef acq).fn
    | some (.swapFin st acq v) => .uncancelable (HL.fmBody st acq v).fn
    | some (.finRaise fin) => .flatMap (descIO ioOf n fin) (HL.raiseK iseSwap).fn
    | some (.app f ec) => appIO ioOf n f ec
    | some (.twice fin) => .flatMap (descIO ioOf n fin) (HL.constUse fin).fn
    | none => ioOf c

/-- Fuel of `appIO`/`descIO` (the nesting is at most 4). -/
def appFuel : Nat := 8

/-- The program of a code (`HD` or the caller's `ioOf`). -/
def srcH (ioOf : Val → IO) (c : Val) : IO := appIO.descIO ioOf appFuel c

/-- `Resource` codes of this file (`UEnv.resOf`), over the caller's `base`. -/
def resOfH (base : Val → Option Resource.Res) (c : Val) : Option Resource.Res :=
  match ofCloVal c with
  | some (k, 20, []) => if k == effNs then some (.pure .none) else base c
  | some (k, 21, [inner]) =>
    if k == effNs then (base inner).map fun r => .bind r HL.someK.id else base c
  | _ => base c

/-- The `Bind` function `someK` (`a => Resource.pure(Some(a))`), for `REnv.bind`. -/
def bindH (base : Nat → Val → Except Err Resource.Res) (k : Nat) (a : Val) : Except Err Resource.Res :=
  if k == HL.someK.id then .ok (.pure (.some a)) else base k a

private def ret (x : Val) (es : List UserEffect := []) : UserResult := { effects := es, out := .ret x }
private def prog (p : IO) : UserResult := { out := .prog p }
private def illTyped : UserResult := { out := .throw illErr }

/-- The variant of an object after the factory variants (factory variants do not change the
methods). -/
def objV (v : Nat) : Nat := if v ≤ 4 then 0 else v

/-- Run closure `l` on `arg` with view `w`. `uc` calls user functions and other mirrors;
`ioOf` rebuilds the caller's source codes (the `fin` of `allocated`). -/
def call (uc : Nat → Val → View → UserResult) (ioOf : Val → IO) (l : HL) (arg : Val) (w : View) :
    UserResult :=
  match l with
  | .semK kind v init f =>
    match arg with
    | .fn s =>
      let initR := if kind == 0 then init else pureNoneRes
      prog (Bracket.bracketFullIO (HL.mkAcq s initR v).id (HL.useK s kind v init f).id HL.relK.id)
    | _ => illTyped
  -- `acquire.map(a => a -> release(a)).map { case (a, release) => (a, _ => release) }`
  | .mkAcq s init v => prog (.map (.map (initIO s init) (HL.makePair s v).fn) HL.applyPair.fn)
  | .makePair s v =>
    match arg with
    | .ref st => ret (.pair arg (HD.finalize s st v).toVal)
    | _ => illTyped
  | .applyPair =>
    match arg with
    | .pair a d => ret (.pair a (HL.constF d).v)
    | _ => illTyped
  | .useK s kind v init f =>
    match arg with
    | .pair (.ref st) _ =>
      let ov := objV v
      if kind == 3 then
        -- `.evalMap(hotswap => hotswap.swap(initial).tupleLeft(hotswap))`: `Eval` (`R:192-193`)
        prog (.flatMap (.map (hswapIO s st init ov) (HL.tupleLeft (hsVal s st ov)).fn) (HL.evalOut f).fn)
      else if kind == 2 then uc f (hsVal s st ov) w
      else uc f (neVal s st ov) w
    | _ => illTyped
  | .relK =>
    match arg with
    | .pair (.pair _ relV) oc => prog (appIO ioOf appFuel relV (Semaphore.exitCaseOf oc))
    | _ => illTyped
  | .tupleLeft h => ret (.pair h arg)
  | .evalOut f => uc f arg w
  | .initBody s init =>
    match arg with
    | .poll m p => prog (.flatMap (IO.applyPoll (ResourceUse.allocatedIO init) m p) (HL.initK s m p).fn)
    | _ => illTyped
  | .initK s m p =>
    match arg with
    | .pair r fin => prog (guardedSurroundIO s m p fin (HD.newRefAcq (.pair r fin)).toVal)
    | _ => illTyped
  | .ocAcq s m p fin =>
    match arg with
    | .poll m2 p2 =>
      prog (.onCancel (IO.applyPoll (.uncancelable (HL.xbBody s m p).fn) m2 p2)
        (.flatMap (srcH ioOf fin) HL.unitK.fn))
    | _ => illTyped
  | .xbBody s m p =>
    match arg with
    | .poll m3 p3 =>
      prog (.flatMap (.map (IO.applyPoll (IO.applyPoll (.uncancelable (HL.exclRA s).fn) m p) m3 p3)
        (HL.mkB m p).fn) HL.rel2K.fn)
    | _ => illTyped
  | .exclRA s =>
    match arg with
    | .poll m p => prog (.map (IO.applyPoll (Semaphore.acquireNIO s maxPermits) m p) (HL.exclPair s).fn)
    | _ => illTyped
  | .exclPair s => ret (.pair arg (HL.constF (HD.relMax s).toVal).v)
  | .mkB m p =>
    match arg with
    | .pair a rel => ret (.pair a (HL.pollRel rel m p).v)
    | _ => illTyped
  | .rel2K =>
    match arg with
    | .pair b rel => prog (.pure (.pair b (HL.rel2 rel).v))
    | _ => illTyped
  | .constUse d => prog (srcH ioOf d)
  | .unitK => prog (.pure .unit)
  | .getAndSet st => ret (w.refs.getD st .unit) [.writeRef st .none]
  | .finSel s v =>
    match arg with
    | .pair _ fin =>
      -- variant 3 (not Cats Effect code): the release is dropped; variant 4: run twice
      if v == 3 then prog (.pure .unit)
      else if v == 4 then prog (exclSurroundIO s (HD.twice fin).toVal)
      else prog (exclSurroundIO s fin)
    -- `raise(...)` = `F.raiseError(...)`: an `Error` node (not a throw of the lambda)
    | .none => prog (.error iseFinalized)
    | _ => illTyped
  | .swapBody s st next v =>
    match arg with
    | .poll m p => prog (.flatMap (IO.applyPoll (ResourceUse.allocatedIO next) m p) (HL.swapK s st m p v).fn)
    | _ => illTyped
  | .swapK s st m p v =>
    match arg with
    | .pair r fin => prog (guardedSurroundIO s m p fin (HD.swapFin st (.pair r fin) v).toVal)
    | _ => illTyped
  | .fmBody st acq v => prog (.flatMap (.delay (HL.fmModify st acq v).fn) HL.flattenK.fn)
  | .fmModify st acq v =>
    match w.refs.getD st .unit with
    -- `case Acquired(_, fin) => next -> fin`; variant 8 (not Cats Effect code): `fin *> fin`
    | .pair _ fin => ret (if v == 8 then (HD.twice fin).toVal else fin) [.writeRef st acq]
    -- `case Finalized => Finalized -> (fin *> raise(...))`
    | .none =>
      match acq with
      | .pair _ finN => ret (HD.finRaise finN).toVal [.writeRef st .none]
      | _ => illTyped
    | _ => illTyped
  | .flattenK => prog (srcH ioOf arg)
  | .raiseK e => prog (.error e)
  | .getAcq s st g =>
    match arg with
    | .poll m p =>
      -- `g = 1` (not Cats Effect code): no lock; `g = 2`: two permits
      let acq : IO := if g == 1 then .pure .unit else IO.applyPoll (Semaphore.acquireNIO s (if g == 2 then 2 else 1)) m p
      prog (.map (.flatMap acq (HL.getThen s st g).fn) (HL.getPair s g).fn)
    | _ => illTyped
  | .getThen s st g => prog (.flatMap (.delay (HL.stGet st).fn) (HL.getSel s g).fn)
  | .stGet st => ret (w.refs.getD st .unit)
  | .getSel s g =>
    match arg with
    | .pair r _ => prog (.pure r)
    -- `g = 3` (fixed twin, not Cats Effect code): `semaphore.release *> raise(...)`
    | _ => if g == 3 then prog (.flatMap (Semaphore.releaseNIO s 1) (HL.raiseK iseGet).fn)
           else prog (.error iseGet)
  | .getPair s g => ret (.pair arg (HL.constF (if g == 1 then HD.unit else HD.rel1 s).toVal).v)
  | .useF f =>
    match arg with
    | .pair a _ => uc f a w
    | _ => illTyped
  | .goAcq s st g =>
    match arg with
    | .poll m p => prog (.flatMap (IO.applyPoll (.uncancelable (HL.gacBody s st g).fn) m p) HL.optSel.fn)
    | _ => illTyped
  | .gacBody s st g =>
    match arg with
    | .poll m p =>
      let acq : IO := if g == 1 then .pure .unit else IO.applyPoll (Semaphore.acquireNIO s (if g == 2 then 2 else 1)) m p
      prog (.flatMap (.map (.flatMap acq (HL.getThen s st g).fn) (HL.getPair s g).fn) HL.rel2K.fn)
    | _ => illTyped
  | .optSel =>
    match arg with
    | .pair .none fin =>
      prog (.flatMap (appIO ioOf appFuel fin (.ocSucceeded .unit))
        (HL.constPure (.pair .none (HL.constF HD.unit.toVal).v)).fn)
    | .pair _ _ => prog (.pure arg)
    | _ => illTyped
  | .constPure x => prog (.pure x)
  | .thenGet s st v => prog (getOptUseIO s st HL.optGet.id (if v == 50 then 50 else 0))
  | .optGet =>
    match arg with
    | .some r => prog (.pure r)
    | .none => { out := .throw nseErr }
    | _ => illTyped
  | .newRef x => ret (.ref w.refs.length) [.allocRef x]
  | .someK => ret (.some arg)
  | .obj s st v =>
    match methodIO false s st v arg with
    | some io => prog io
    | none => illTyped
  | .hobj s st v =>
    match methodIO true s st v arg with
    | some io => prog io
    | none => illTyped
  | .constF d => prog (srcH ioOf d)
  | .pollRel _ _ _ | .rel2 _ => prog (appIO ioOf appFuel (HL.v l) arg)

/-- The closures of this mirror (`WellFormed`). -/
def isLib (id : Nat) : Bool := (HL.ofId? id).isSome

/-! ## Environment -/

/-- Dispatch: this mirror, `Semaphore`, `Bracket`, then the `Resource` mirrors (`ResourceUse.uDisp`,
with the `UEnv` that `mkU` builds over the dispatcher one level down) and user code `u`. The
`Resource` user acquire functions (`AllocFn.user`) call back into the dispatcher, so the
recursion has fuel. -/
def dispatch (mkU : UserEnv → ResourceUse.UEnv) (u : UserEnv) : Nat → Nat → Val → View → UserResult
  | 0, id, arg, v => u.callV id arg v
  | fuel + 1, id, arg, v =>
    let lower : UserEnv := { call := fun i a r => dispatch mkU u fuel i a { refs := r },
                             callV := dispatch mkU u fuel }
    let U := mkU lower
    let ioOf := srcH (ResourceUse.srcU U)
    match HL.ofId? id with
    | some l => call (dispatch mkU u fuel) ioOf l arg v
    | none =>
      match Semaphore.SL.ofId? id with
      | some l => Semaphore.call (dispatch mkU u fuel) l arg v
      | none =>
        match Bracket.BLam.ofId? id with
        | some l => Bracket.call (dispatch mkU u fuel) ioOf l arg v
        | none => ResourceUse.uDisp U (dispatch mkU u fuel) id arg v

/-- Dispatcher fuel. -/
def dispFuel : Nat := 24

/-- The environment with this mirror. -/
def env (mkU : UserEnv → ResourceUse.UEnv) (u : UserEnv) : UserEnv where
  call id arg refs := dispatch mkU u dispFuel id arg { refs }
  callV := dispatch mkU u dispFuel

end CatsEffectInLean.Std.Hotswap
