import CatsEffectInLean.Model.Mutex

/-!
# `std.AtomicCell` (mirror; Phase 7, track A)

`AtomicCell[IO]` (`std/shared/src/main/scala/cats/effect/std/AtomicCell.scala`, `AC` below) at
`v3.7.1`. Two implementations, mirrored as twins (decision 68):

* `AsyncImpl` (`AC:210-240`): a `@volatile var cell` and the lock of a `Mutex`. `of` builds it when
  the `Concurrent[F]` instance is an `Async[F]` (`AC:133-139`), so `AtomicCell[IO].of(a)` is always
  this one.
* `ConcurrentImpl` (`AC:189-208`): a `Ref` and the lock of a `Mutex`. `of` builds it for an `F` that
  is only `Concurrent` (`AC:137-138`, `AC:163-170`).

Both extend `CommonImpl` (`AC:173-187`), which derives `modify`, `evalUpdate`, `evalGetAndUpdate`,
`evalUpdateAndGet` from `evalModify`; `update`, `getAndUpdate`, `updateAndGet`, `getAndSet` are the
defaults of the abstract class (`AC:73-112`), which call `modify`.

```scala
def of[A](init: A)(implicit F: Concurrent[F]): F[AtomicCell[F, A]] =              // AC:133-139
  F match { case f: Async[F] => AtomicCell.async(init)(f); case _ => AtomicCell.concurrent(init) }
def empty[A](implicit M: Monoid[A], F: Concurrent[F]) = of(M.empty)                // AC:148-149
def async[F[_], A](init: A)(implicit F: Async[F]) =                                 // AC:156-161
  Mutex.apply[F].map(mutex => new AsyncImpl(init, lock = mutex.lock))
def concurrent[F[_], A](init: A)(implicit F: Concurrent[F]) =                       // AC:163-170
  (Ref.of[F, A](init), Mutex.apply[F]).mapN { (ref, mutex) => new ConcurrentImpl(ref, lock = mutex.lock) }
override def modify[B](f: A => (A, B)): F[B] = evalModify(a => F.pure(f(a)))       // AC:176-177
override def evalUpdate(f: A => F[A]) = evalModify(a => f(a).map(aa => (aa, ())))  // AC:179-180
override def evalGetAndUpdate(f: A => F[A]) = evalModify(a => f(a).map(aa => (aa, a)))   // AC:182-183
override def evalUpdateAndGet(f: A => F[A]) = evalModify(a => f(a).map(aa => (aa, aa)))  // AC:185-186
// ConcurrentImpl                                                                   // AC:195-207
get = ref.get;  set(a) = lock.surround(ref.set(a))
evalModify(f) = lock.surround { ref.get.flatMap(f).flatMap { case (a, b) => ref.set(a).as(b) } }
// AsyncImpl                                                                        // AC:216-239
get = F.delay(cell);  set(a) = lock.surround(F.delay { cell = a })
evalModify(f) = lock.surround { F.delay(cell).flatMap(f).flatMap { case (a, b) => F.delay { cell = a; b } } }
```

## The operations of `F = IO`

* `F.delay(x)` = `IO(x)` = `Delay` (`IO.scala:2104`, `:1284`); `F.pure` = `IO.pure` = `Pure`
  (`IO.scala:2017-2018`, `:1640`); `flatMap`/`map` syntax = the instance methods = `IO#flatMap`/`IO#map`
  (`IO.scala:2098-2102`, `:579`); `fa.as(b)` = `IO#as` = `map(_ => b)` (`IO.scala:2008-2009`, `:182-183`).
* `Ref.of[F, A](init)` with only `Concurrent[F]` in scope: `F.ref(a)` = `IO.ref(a)` = `IO(Ref.unsafe(a))`
  (`kernel/shared/src/main/scala/cats/effect/kernel/Ref.scala:250`, `:208-211`; `IO.scala:2161`,
  `:1822`); `SyncRef#get` = `F.delay(ar.get)`, `set(a)` = `F.delay(ar.set(a))`
  (`kernel/jvm-native/src/main/scala/cats/effect/kernel/SyncRef.scala:30`, `:32`).
* `(fa, fb).mapN(f)` (cats-core 2.13.0, `cats/syntax/TupleSemigroupalSyntax.scala:40`,
  `cats/SemigroupalArityFunctions.scala:29-30`) = `F.map(F.product(fa, fb)) { case (a, b) => f(a, b) }`;
  `product` is `FlatMap#product` (`cats/FlatMap.scala:107-108`; the `IO` instance does not override it)
  = `fa.flatMap(a => fb.map(b => (a, b)))`.
* `lock.surround(fa)` = `lock.use(_ => fa)` (`kernel/.../Resource.scala:572-573`); `mutex.lock` is the
  `val` of `Mutex.ConcurrentImpl` (`Mutex.scala:92-93`): `Mutex.lockUseIO` of `Model/Mutex.lean`.
  The `use` function `_ => fa` returns the term that `surround` built before; building is pure, so the
  closure builds it when it is called.
* The `var cell` of `AsyncImpl` is a `Ref` cell of the model (allocated by the constructor, in the
  `map` function of `async`); `F.delay(cell)` reads it, `F.delay { cell = a; b }` writes it in one step.

## Encoding

Closures `AL` (namespace 110; track A: 110..119). The cell object (`new AsyncImpl(...)` or
`new ConcurrentImpl(...)`) is the value `cellV k c q v`: a reference to `AL.obj k c q v`, with `k = 0`
for `AsyncImpl` and `k = 1` for `ConcurrentImpl`, `c` the cell (`var` or `Ref`), `q` the queue cell of
the mutex (the mutex object is `Mutex.mutexId q`; the cell object holds `.ref q`, not a reference to
the mutex object: a closure code that embeds another closure reference doubles in size, and the
difftest decodes these codes at every step). User functions (`f` of `modify`, `evalModify`, ...) are closure ids: they can raise, suspend,
run twice and race with cancel (they are called by the run loop or by the mirror closures through the
dispatcher `uc`). `AL.op*` are the public operations for user code (decision 58).

Variants (not Cats Effect code; decision 63 battery): `v = 0` is Cats Effect v3.7.1. Operation `i`
(`opIdx`) with variant `v = 4 * i + w + 1` raises (`w = 0`, `wrongErr`), never returns (`w = 1`), drops
its effect (`w = 2`: the update is not written, `set` does not write, `get` answers `()`) or doubles it
(`w = 3`: the operation runs twice). Variant `100` runs `set` and the `evalModify` body without the
lock (the wrong-function test of `acExclusive`). Variant `oneSided + v` (`oneSided = 200`) applies
`v` to `ConcurrentImpl` only (the wrong-function test of `acTwin`). The variant is a field of the cell
object, so a cell made with variant `v` keeps it.
-/

namespace CatsEffectInLean.Std.AtomicCell

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec

/-- The namespace of these closures (track A: 110..119). -/
def ns : Nat := 110

/-- The error of a wrong variant that raises (`ns * 100000 + 1`; not Cats Effect code). -/
def wrongErr : Err := { code := 11000001 }

/-- An ill-typed call (a value of the wrong shape; never in a well-typed Scala program). -/
def illErr : Err := { code := Semaphore.illCode, kind := .fatal }

/-- The operations, in `opIdx` order (`AC:53-112`); `of` is 11, `empty` 12. -/
def opGet : Nat := 0
def opSet : Nat := 1
def opModify : Nat := 2
def opEvalModify : Nat := 3
def opUpdate : Nat := 4
def opEvalUpdate : Nat := 5
def opGetAndUpdate : Nat := 6
def opEvalGetAndUpdate : Nat := 7
def opUpdateAndGet : Nat := 8
def opEvalUpdateAndGet : Nat := 9
def opGetAndSet : Nat := 10
def opOf : Nat := 11
def opEmpty : Nat := 12

/-- The variant code of operation `i`, wrong kind `w` (0 raises, 1 hangs, 2 drops, 3 doubles). -/
def vcode (i w : Nat) : Nat := 4 * i + w + 1

/-- The base of the one-sided variants: `oneSided + v` applies variant `v` to `ConcurrentImpl` only
(the wrong-function test of `acTwin`; review batch 19, C2). -/
def oneSided : Nat := 200

/-- The closures. Fields: `k` the implementation (0 `AsyncImpl`, 1 `ConcurrentImpl`), `c` the cell,
`m` the mutex object id, `v` the variant, `f`/`g` a function (closure id), `w` 1 = drop the write
(variant only). -/
inductive AL where
  /-- The cell object (`q`: the queue cell of its mutex). A value. -/
  | obj (k c q v : Nat)
  /-- `mutex => new AsyncImpl(init, lock = mutex.lock)` (`AC:161`, `AC:216`). -/
  | mkAsync (init : Val) (v : Nat)
  /-- `a => fb.map(b => (a, b))` of `FlatMap#product` (`cats/FlatMap.scala:108`). -/
  | prodK (v : Nat)
  /-- `b => (a, b)` of `FlatMap#product`. -/
  | pairK (a : Val)
  /-- `{ case (a0, a1) => f(a0, a1) }` of `map2` with `f = (ref, mutex) => new ConcurrentImpl(ref,
  mutex.lock)` (`AC:168-170`). -/
  | mkConc (v : Nat)
  /-- The thunk of `F.delay(cell)` / `ar.get` (`AC:219-221`, `AC:232`; `SyncRef.scala:30`). -/
  | readK (c : Nat)
  /-- The thunk of `F.delay { cell = a }` / `ar.set(a)` (`AC:225-227`; `SyncRef.scala:32`). -/
  | writeK (c : Nat) (a : Val)
  /-- The thunk of `F.delay { cell = a; b }` (`AC:234-237`). -/
  | writeRetK (c : Nat) (a b : Val)
  /-- `_ => b` of `IO#as` (`IO.scala:182-183`). -/
  | asK (b : Val)
  /-- `{ case (a, b) => ref.set(a).as(b) }` (`AC:203-206`) / `{ case (a, b) => F.delay { cell = a;
  b } }` (`AC:232-238`), by `k`. -/
  | commit (k c w : Nat)
  /-- `_ => F.delay { cell = a }` / `_ => ref.set(a)`: the `use` function of `lock.surround` in
  `set` (`AC:199`, `AC:224-228`). -/
  | setBody (c : Nat) (a : Val) (w : Nat)
  /-- `_ => F.delay(cell).flatMap(f).flatMap(...)` / `_ => ref.get.flatMap(f).flatMap(...)`: the
  `use` function of `lock.surround` in `evalModify` (`AC:202-207`, `AC:231-239`). -/
  | modBody (k c f w : Nat)
  /-- `a => F.pure(f(a))` (`AC:177`). -/
  | pureK (f : Nat)
  /-- `a => (f(a), ())` (`update`, `AC:74`). -/
  | updK (f : Nat)
  /-- `a => (f(a), a)` (`getAndUpdate`, `AC:85`). -/
  | gauK (f : Nat)
  /-- `a => { val aa = f(a); (aa, aa) }` (`updateAndGet`, `AC:97-100`). -/
  | uagK (f : Nat)
  /-- `_ => a` (`getAndSet`, `AC:112`). -/
  | constK (a : Val)
  /-- `a => f(a).map(aa => (aa, ()))` (`evalUpdate`, `AC:180`). -/
  | euK (f : Nat)
  /-- `aa => (aa, ())`. -/
  | pairUnitK
  /-- `a => f(a).map(aa => (aa, a))` (`evalGetAndUpdate`, `AC:183`). -/
  | egauK (f : Nat)
  /-- `aa => (aa, a)`. -/
  | pairOldK (a : Val)
  /-- `a => f(a).map(aa => (aa, aa))` (`evalUpdateAndGet`, `AC:186`). -/
  | euagK (f : Nat)
  /-- `aa => (aa, aa)`. -/
  | dupK
  /-- Variant only (not Cats Effect code): `d => d.get` of a new `Deferred` (never returns). -/
  | neverK
  /-- Variant only: `_ => op` (the second run of a "doubles" variant). -/
  | again (i cell : Nat) (arg : Val)
  /-- Public operations for user code (decision 58): `_ => cell.<op>(arg)` (`i` = `opIdx`). -/
  | op (i cell : Nat) (arg : Val)
  /-- `_ => AtomicCell[IO].of(init)` (`k = 0`) or the `of` of a `Concurrent`-only `F` (`k = 1`). -/
  | opNew (k : Nat) (init : Val)
  /-- `_ => AtomicCell[IO].empty` with `M.empty = e`. -/
  | opNewEmpty (k : Nat) (e : Val)
  deriving DecidableEq, Repr

def AL.toVal : AL → Val
  | .obj k c q v => cloVal ns 0 [.nat k, .ref c, .ref q, .nat v]
  | .mkAsync init v => cloVal ns 1 [init, .nat v]
  | .prodK v => cloVal ns 2 [.nat v]
  | .pairK a => cloVal ns 3 [a]
  | .mkConc v => cloVal ns 4 [.nat v]
  | .readK c => cloVal ns 5 [.ref c]
  | .writeK c a => cloVal ns 6 [.ref c, a]
  | .writeRetK c a b => cloVal ns 7 [.ref c, a, b]
  | .asK b => cloVal ns 8 [b]
  | .commit k c w => cloVal ns 9 [.nat k, .ref c, .nat w]
  | .setBody c a w => cloVal ns 10 [.ref c, a, .nat w]
  | .modBody k c f w => cloVal ns 11 [.nat k, .ref c, .fn f, .nat w]
  | .pureK f => cloVal ns 12 [.fn f]
  | .updK f => cloVal ns 13 [.fn f]
  | .gauK f => cloVal ns 14 [.fn f]
  | .uagK f => cloVal ns 15 [.fn f]
  | .constK a => cloVal ns 16 [a]
  | .euK f => cloVal ns 17 [.fn f]
  | .pairUnitK => cloVal ns 18 []
  | .egauK f => cloVal ns 19 [.fn f]
  | .pairOldK a => cloVal ns 20 [a]
  | .euagK f => cloVal ns 21 [.fn f]
  | .dupK => cloVal ns 22 []
  | .neverK => cloVal ns 23 []
  | .again i cell arg => cloVal ns 24 [.nat i, .fn cell, arg]
  | .op i cell arg => cloVal ns 40 [.nat i, .fn cell, arg]
  | .opNew k init => cloVal ns 41 [.nat k, init]
  | .opNewEmpty k e => cloVal ns 42 [.nat k, e]

def AL.ofFields : Nat → List Val → Option AL
  | 0, [.nat k, .ref c, .ref q, .nat v] => some (.obj k c q v)
  | 1, [init, .nat v] => some (.mkAsync init v)
  | 2, [.nat v] => some (.prodK v)
  | 3, [a] => some (.pairK a)
  | 4, [.nat v] => some (.mkConc v)
  | 5, [.ref c] => some (.readK c)
  | 6, [.ref c, a] => some (.writeK c a)
  | 7, [.ref c, a, b] => some (.writeRetK c a b)
  | 8, [b] => some (.asK b)
  | 9, [.nat k, .ref c, .nat w] => some (.commit k c w)
  | 10, [.ref c, a, .nat w] => some (.setBody c a w)
  | 11, [.nat k, .ref c, .fn f, .nat w] => some (.modBody k c f w)
  | 12, [.fn f] => some (.pureK f)
  | 13, [.fn f] => some (.updK f)
  | 14, [.fn f] => some (.gauK f)
  | 15, [.fn f] => some (.uagK f)
  | 16, [a] => some (.constK a)
  | 17, [.fn f] => some (.euK f)
  | 18, [] => some .pairUnitK
  | 19, [.fn f] => some (.egauK f)
  | 20, [a] => some (.pairOldK a)
  | 21, [.fn f] => some (.euagK f)
  | 22, [] => some .dupK
  | 23, [] => some .neverK
  | 24, [.nat i, .fn cell, arg] => some (.again i cell arg)
  | 40, [.nat i, .fn cell, arg] => some (.op i cell arg)
  | 41, [.nat k, init] => some (.opNew k init)
  | 42, [.nat k, e] => some (.opNewEmpty k e)
  | _, _ => none

def AL.id (l : AL) : Nat := 2 * valToNat l.toVal + 1
def AL.fn (l : AL) : Fn := .user l.id

def AL.ofId? (id : Nat) : Option AL :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == ns then AL.ofFields tag fs else none
    | none => none
  else none

/-- The cell value (`q`: the queue cell of the mutex). -/
def cellV (k c q v : Nat) : Val := .fn (AL.obj k c q v).id

/-- The fields `(k, c, m, v)` of a cell object id (`m`: the mutex object id). -/
def cellOf? (cell : Nat) : Option (Nat × Nat × Nat × Nat) :=
  match AL.ofId? cell with
  | some (.obj k c q v) => some (k, c, Mutex.mutexId q, v)
  | _ => none

/-! ## Terms -/

/-- Variant only: a program that never returns (a new `Deferred`, then its `get`). -/
def neverIO : IO := .flatMap (.delay Mutex.ML.newDeferred.fn) AL.neverK.fn

/-- `get` (`AC:195-196`, `AC:218-221`): one `Delay` that reads the cell (`w = 1`: `IO.pure(())`). -/
def getIO (c w : Nat) : IO := if w == 1 then .pure .unit else .delay (AL.readK c).fn

/-- `set(a)` (`AC:198-199`, `AC:223-228`): `lock.surround(<write>)` (`w = 2`, variant 100: no lock). -/
def setIO (c m : Nat) (a : Val) (w : Nat) : IO :=
  if w == 2 then .delay (AL.writeK c a).fn else Mutex.lockUseIO m (AL.setBody c a w).id

/-- `evalModify(f)` (`AC:201-207`, `AC:230-239`): `lock.surround(<read; f; write>)` (`w = 2`, variant
100: the body without the lock). -/
def evalModifyIO (k c m f w : Nat) : IO :=
  if w == 2 then .flatMap (.flatMap (.delay (AL.readK c).fn) (.user f)) (AL.commit k c 0).fn
  else Mutex.lockUseIO m (AL.modBody k c f w).id

/-- `modify(f)` (`AC:176-177`): `evalModify(a => F.pure(f(a)))`. -/
def modifyIO (k c m f w : Nat) : IO := evalModifyIO k c m (AL.pureK f).id w

/-- The operation `i` on the cell `(k, c, m)` with argument `arg` (a value, or `.fn f`), without
variant except the drop flag `w` (`AC:53-112`, `AC:173-239`). -/
def opBase (i k c m : Nat) (arg : Val) (w : Nat) : IO :=
  match i, arg with
  | 0, _ => getIO c w
  | 1, a => setIO c m a w
  | 2, .fn f => modifyIO k c m f w
  | 3, .fn f => evalModifyIO k c m f w
  -- `update(f)` = `modify { a => (f(a), ()) }` (`AC:73-74`)
  | 4, .fn f => modifyIO k c m (AL.updK f).id w
  -- `evalUpdate(f)` = `evalModify(a => f(a).map(aa => (aa, ())))` (`AC:179-180`)
  | 5, .fn f => evalModifyIO k c m (AL.euK f).id w
  -- `getAndUpdate(f)` = `modify { a => (f(a), a) }` (`AC:84-85`)
  | 6, .fn f => modifyIO k c m (AL.gauK f).id w
  -- `evalGetAndUpdate(f)` = `evalModify(a => f(a).map(aa => (aa, a)))` (`AC:182-183`)
  | 7, .fn f => evalModifyIO k c m (AL.egauK f).id w
  -- `updateAndGet(f)` = `modify { a => val aa = f(a); (aa, aa) }` (`AC:96-100`)
  | 8, .fn f => modifyIO k c m (AL.uagK f).id w
  -- `evalUpdateAndGet(f)` = `evalModify(a => f(a).map(aa => (aa, aa)))` (`AC:185-186`)
  | 9, .fn f => evalModifyIO k c m (AL.euagK f).id w
  -- `getAndSet(a)` = `getAndUpdate(_ => a)` (`AC:111-112`)
  | 10, a => modifyIO k c m (AL.gauK (AL.constK a).id).id w
  | _, _ => .error illErr

/-- The operation `i` of the cell object `cell` (its variant applies; `v = 0`: Cats Effect). -/
def opIO (i cell : Nat) (arg : Val) : IO :=
  match cellOf? cell with
  | some (k, c, m, v0) =>
    -- one-sided variants (review batch 19, C2): `v0 = oneSided + v` applies `v` to `ConcurrentImpl`
    -- (`k = 1`) only; `AsyncImpl` runs Cats Effect code
    let v := if oneSided ≤ v0 then (if k == 1 then v0 - oneSided else 0) else v0
    if v == vcode i 0 then .error wrongErr
    else if v == vcode i 1 then neverIO
    else if v == vcode i 2 then opBase i k c m arg 1
    else if v == vcode i 3 then .flatMap (opBase i k c m arg 0) (AL.again i cell arg).fn
    else if v == 100 then opBase i k c m arg 2
    else opBase i k c m arg 0
  | none => .error illErr

/-- `AtomicCell[F].of(init)` (`AC:133-139`): `k = 0` (the instance is an `Async`, as for `IO`):
`AtomicCell.async(init)` (`AC:156-161`); `k = 1`: `AtomicCell.concurrent(init)` (`AC:163-170`). `i` is
the battery index of the public factory (`of` 11, `empty` 12). -/
def ofIOi (i k : Nat) (init : Val) (v : Nat) : IO :=
  if v == vcode i 0 then .error wrongErr
  else if v == vcode i 1 then neverIO
  else if k == 0 then .map Mutex.newIO (AL.mkAsync init v).fn
  else .map (.flatMap (.delay (Mutex.ML.newRef init).fn) (AL.prodK v).fn) (AL.mkConc v).fn

/-- `AtomicCell[F].of(init)`. -/
def ofIO (k : Nat) (init : Val) (v : Nat := 0) : IO := ofIOi opOf k init v

/-- `AtomicCell[F].empty[A]` (`AC:148-149`): `of(M.empty)`; `e` is `M.empty` of the user's `Monoid`. -/
def emptyIO (k : Nat) (e : Val) (v : Nat := 0) : IO := ofIOi opEmpty k e v

/-! ## The closures -/

private def ret (v : Val) : UserResult := { out := .ret v }
private def prog (p : IO) : UserResult := { out := .prog p }
def illTyped : UserResult := { out := .throw illErr }

/-- The result `r` of a pure user function, mapped by `g` (a throw stays; a program is ill-typed). -/
def mapPure (r : UserResult) (g : Val → UserOut) : UserResult :=
  match r.out with
  | .ret x => { r with out := g x }
  | .throw _ => r
  | .prog _ => { r with out := .throw illErr }

/-- The result `r` of an effectful user function `A => F[A]`, mapped by `g` (`.map(g)`). -/
def mapEff (r : UserResult) (g : Fn) : UserResult :=
  match r.out with
  | .prog p => { r with out := .prog (.map p g) }
  | .throw _ => r
  | .ret _ => { r with out := .throw illErr }

/-- Run closure `l`. `uc` runs a function id (a user closure, or a closure of this mirror). -/
def call (uc : Nat → Val → View → UserResult) (l : AL) (arg : Val) (v : View) : UserResult :=
  match l with
  | .obj .. => illTyped
  | .mkAsync init vv =>
    match arg with
    -- `new AsyncImpl(init, ...)`: the constructor allocates `cell` (`AC:216`)
    | .fn m =>
      match Mutex.mutexRef? m with
      | some q => { effects := [.allocRef init], out := .ret (cellV 0 v.refs.length q vv) }
      | none => illTyped
    | _ => illTyped
  | .prodK _ =>
    match arg with
    | .ref r => prog (.map Mutex.newIO (AL.pairK (.ref r)).fn)
    | _ => illTyped
  | .pairK a => ret (.pair a arg)
  | .mkConc vv =>
    match arg with
    | .pair (.ref r) (.fn m) =>
      match Mutex.mutexRef? m with
      | some q => ret (cellV 1 r q vv)
      | none => illTyped
    | _ => illTyped
  | .readK c =>
    match v.refs[c]? with
    | some x => ret x
    | none => illTyped
  | .writeK c a => { effects := [.writeRef c a], out := .ret .unit }
  | .writeRetK c a b => { effects := [.writeRef c a], out := .ret b }
  | .asK b => ret b
  | .commit k c w =>
    match arg with
    | .pair a b =>
      if w == 1 then prog (.pure b)
      else if k == 0 then prog (.delay (AL.writeRetK c a b).fn)
      else prog (.map (.delay (AL.writeK c a).fn) (AL.asK b).fn)
    | _ => illTyped
  | .setBody c a w => prog (if w == 1 then .pure .unit else .delay (AL.writeK c a).fn)
  | .modBody k c f w => prog (.flatMap (.flatMap (.delay (AL.readK c).fn) (.user f)) (AL.commit k c w).fn)
  | .pureK f => mapPure (uc f arg v) fun x => .prog (.pure x)
  | .updK f => mapPure (uc f arg v) fun x => .ret (.pair x .unit)
  | .gauK f => mapPure (uc f arg v) fun x => .ret (.pair x arg)
  | .uagK f => mapPure (uc f arg v) fun x => .ret (.pair x x)
  | .constK a => ret a
  | .euK f => mapEff (uc f arg v) AL.pairUnitK.fn
  | .pairUnitK => ret (.pair arg .unit)
  | .egauK f => mapEff (uc f arg v) (AL.pairOldK arg).fn
  | .pairOldK a => ret (.pair arg a)
  | .euagK f => mapEff (uc f arg v) AL.dupK.fn
  | .dupK => ret (.pair arg arg)
  | .neverK =>
    match arg with
    | .deferred d => prog (IO.deferredGetOf d (v.deferred d))
    | _ => illTyped
  | .again i cell a =>
    match cellOf? cell with
    | some (k, c, m, _) => prog (opBase i k c m a 0)
    | none => illTyped
  | .op i cell a => prog (opIO i cell a)
  | .opNew k init => prog (ofIO k init)
  | .opNewEmpty k e => prog (emptyIO k e)

/-! ## Dispatch -/

/-- The environment of a program that uses `AtomicCell`: these closures, the `Semaphore`/`Mutex`
closures, the `Bracket` mirror (`lock.use`), and user code `u` (even ids). -/
def dispatch (u : UserEnv) : Nat → Val → View → UserResult :=
  fun id arg v => go u 8 id arg v
where
  go (u : UserEnv) : Nat → Nat → Val → View → UserResult
  | 0, id, arg, v => u.callV id arg v
  | fuel + 1, id, arg, v =>
    match AL.ofId? id with
    | some l => call (go u fuel) l arg v
    | none =>
      match Semaphore.SL.ofId? id with
      | some l => Semaphore.call (go u fuel) l arg v
      | none =>
        match Mutex.ML.ofId? id with
        | some l => Mutex.call l arg v
        | none =>
          match Bracket.BLam.ofId? id with
          | some l => Bracket.call (go u fuel) (fun _ => .error illErr) l arg v
          | none => u.callV id arg v

def env (u : UserEnv) : UserEnv where
  call id arg refs := dispatch u id arg { refs }
  callV := dispatch u

end CatsEffectInLean.Std.AtomicCell
