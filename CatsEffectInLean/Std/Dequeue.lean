import CatsEffectInLean.Model.Codec

/-!
# `std.Dequeue`: `BankersQueue` and `BoundedDequeue` (mirror; Phase 7, track D)

`D` = `std/shared/src/main/scala/cats/effect/std/Dequeue.scala`, `BQ` =
`std/shared/src/main/scala/cats/effect/std/internal/BankersQueue.scala`, `QK` =
`std/shared/src/main/scala/cats/effect/std/QueueSink.scala`, `QS` =
`std/shared/src/main/scala/cats/effect/std/QueueSource.scala`, all at `v3.7.1`.

`Dequeue.bounded[F, A](capacity)` takes a `GenConcurrent[F, ?]`; with `F = IO` the instance is
`IO.asyncForIO`. There is one implementation, `BoundedDequeue` (`D:121-269`); `unbounded` is
`bounded(Int.MaxValue)` (`D:84-85`). The class is close to `Queue.AbstractQueue` with
`BoundedQueue` (track Q, `Std/QueueConcurrent.lean`); the differences (the twins of this track):

* `_take` releases an offerer whenever the buffer is not empty and an offerer waits (`D:208-212`);
  `AbstractQueue#take` does it only if `size - 1 < capacity` (`Queue.scala:437-446`).
* `bounded(0)` is allowed (`D:271-272`: `require(capacity >= 0)`); `BoundedQueue` needs
  `capacity > 0` (`Queue.scala:515`).
* The buffer is a `BankersQueue` with both ends (`BQ:29-79`), not a `scala.collection.immutable.Queue`.

## How the Scala code maps to the model

As in `Std/QueueConcurrent.lean` (same `F = IO` facts):

* `F.ref(x)` = `IO(Ref.unsafe(x))` (`IO.scala:2161`, `:1822`): a `Delay` thunk that allocates a cell.
  `SyncRef#get` = `F.delay(ar.get)`, `update` = `F.delay(spin())`, `modify` = `F.delay(spin)`
  (`kernel/jvm-native/src/main/scala/cats/effect/kernel/SyncRef.scala:30`, `:65-73`, `:86-95`): one
  atomic model step each. `flatModify(f)` = `F.uncancelable(_ => F.flatten(modify(f)))`
  (`kernel/shared/src/main/scala/cats/effect/kernel/Ref.scala:123-124`).
* `F.deferred` = `IO(new IODeferred)` (`IO.scala:2163`, `:1824`); `complete(x)` is one thunk
  (`IODeferred.scala:62-69`); every `get` here is built (inside the `modify` function) on a
  `Deferred` that nobody completed yet, so it reads `initial` (`IO.deferredGetOf d none`).
* `F.uncancelable` = `Uncancelable`; `poll` = `IO.applyPoll`; `onCancel` = `OnCancel`; `flatten` =
  `flatMap(x => x)`; `void`, `as` = `map`; `fa *> fb` = `flatMap(_ => fb)` with a strict `fb` (built
  when `*>` is called; `thenD`). `ifM(t, f)` (cats `FlatMap.ifM`) = `flatMap(if (_) t else f)` with
  by-name `t`, `f`.
* `modify` returns `F[F[...]]`: the inner `F` is a descriptor value (`descIO`), as in track Q.
* `this` is the dequeue object, a closure reference `Val.fn o` (decision 58) whose value holds the
  capacity, the state `Ref` and the variant (`objVal`). User code that holds the dequeue holds only
  `Val.fn o`. Calling the object as a function gives a non-fatal error (`objCallErr`).
* `ScalaQueue` = list (`enqueue` appends, `dequeue` takes the head); `filter(_ ne x)` compares
  `Deferred` ids.
* `BankersQueue` is pure data: `BQ.*` below mirror its methods line by line on lists. Lengths are
  `Nat` (`Int` in Scala; no overflow below `Int.MaxValue` elements). `front.head`/`back.head` are
  `head?` (the lengths match the lists in every state that the methods build, so `None` never
  happens; it would make `ma.get` throw, `NoSuchElementException`).

## The `N` operations (`D:316-377`, `D:444-500`)

* `tryTakeBackN(maxN)`/`tryTakeFrontN(maxN)` = `_tryTakeN(tryTakeBack/Front)(maxN)` (`D:359-377`);
  `tryTakeN(maxN)` of a dequeue is the `QueueSource` default `QueueSource.tryTakeN(maxN, tryTake)`
  (`QS:58-75`) with `tryTake = tryTakeFront` (`D:357`): the same loop and the same `IO` terms as
  `tryTakeFrontN`. `assertMaxNPositive` throws before an `IO` exists for `Some(n <= 0)`
  (`D:382-386`): outside the model (`maxN = some n` needs `n >= 1`; `none` is `Int.MaxValue`).
* `tryOfferBackN(list)`/`tryOfferFrontN(list)` = `_tryOfferN(list)(tryOfferBack/Front)` (`D:492-500`):
  the first element goes through `_tryOffer`, but the recursion is `tryOfferN(t)` = the `QueueSink`
  default `QueueSink.tryOfferN(t, tryOffer)` (`QK:57-58`, `:64-72`) with `tryOffer = tryOfferBack`
  (`D:490`). So `tryOfferFrontN` offers its first element at the front and the others at the back
  (CE-0120). `tryOfferN(list)` of a dequeue is `QueueSink.tryOfferN(list, tryOffer)`: the same terms
  as `tryOfferBackN`.

## Variants (decision 63 battery; not Cats Effect code)

`v = 0` is Cats Effect v3.7.1. Operation `i` (`opIdx`) with `v = vcode i w`: raises (`w = 0`,
`wrongErr`), never returns (`w = 1`), drops its effect (`w = 2`: offers and `reverse` do nothing,
`tryOffer` answers `false`, `tryOfferN` answers the whole list, `take` answers `0` (never offered),
`tryTake` answers `None`, `tryTakeN` answers `[]`; the honest drops of review batch 13 (a)), or runs
twice (`w = 3`). The `N` operations and the inner calls use the real operations. Variant `50`: the
fixed twin of CE-0120 (the recursion of `_tryOfferN` is `_tryOfferN(t)(_tryOffer)`). Variant `70`
(`vFixedTakeN`): the fixed twin of CE-0121 (the `possible_fix` of `bugs/CE-0121.yaml`: the
`_tryTakeN` loop runs in `F.uncancelable(_ => loop(0, limit, Nil))`). `70` is above every `vcode`
(at most `vcode 15 3 = 64`). The variant is a field of the object.
-/

namespace CatsEffectInLean.Std.Dequeue

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec

/-- The namespace of these closures (track D: 120..129). -/
def ns : Nat := 120

/-- An ill-typed argument (impossible in Scala). -/
def illCode : Nat := 999999

def illErr : Err := { code := illCode, kind := .fatal }

/-- A call of a dequeue object as a function (not possible in Scala). -/
def objCallErr : Err := { code := 12000002 }

/-- The error of a wrong variant that raises (`ns * 100000 + 1`; not Cats Effect code). -/
def wrongErr : Err := { code := 12000001 }

/-- `ma.get` of `None` (`D:205`, `:210`): `NoSuchElementException` (unreachable, see the header). -/
def noSuchErr : Err := { code := 12000003 }

/-- `Int.MaxValue` (`D:85`, `D:375`). -/
def intMax : Nat := 2147483647

/-! ## `BankersQueue` (`BQ:29-79`) -/

/-- `BankersQueue(front, frontLen, back, backLen)` (`BQ:29-33`). -/
structure BQ where
  front : List Val
  frontLen : Nat
  back : List Val
  backLen : Nat
  deriving DecidableEq, Repr

/-- `rebalanceConstant` (`BQ:76`). -/
def rebalanceConstant : Nat := 2

namespace BQ

/-- `BankersQueue.empty` (`BQ:78`). -/
def empty : BQ := ⟨[], 0, [], 0⟩

/-- `nonEmpty` (`BQ:36`). -/
def nonEmpty (q : BQ) : Bool := q.frontLen > 0 || q.backLen > 0

/-- `rebalance()` (`BQ:58-71`). -/
def rebalance (q : BQ) : BQ :=
  if q.frontLen > rebalanceConstant * q.backLen + 1 then
    let i := (q.frontLen + q.backLen) / 2
    let j := q.frontLen + q.backLen - i
    let f := q.front.take i
    let b := q.back ++ (q.front.drop i).reverse
    ⟨f, i, b, j⟩
  else if q.backLen > rebalanceConstant * q.frontLen + 1 then
    let i := (q.frontLen + q.backLen) / 2
    let j := q.frontLen + q.backLen - i
    let f := q.front ++ (q.back.drop j).reverse
    let b := q.back.take j
    ⟨f, i, b, j⟩
  else q

/-- `pushFront(a)` (`BQ:38-39`). -/
def pushFront (q : BQ) (a : Val) : BQ := (⟨a :: q.front, q.frontLen + 1, q.back, q.backLen⟩ : BQ).rebalance

/-- `pushBack(a)` (`BQ:41-42`). -/
def pushBack (q : BQ) (a : Val) : BQ := (⟨q.front, q.frontLen, a :: q.back, q.backLen + 1⟩ : BQ).rebalance

/-- `tryPopFront` (`BQ:44-48`). -/
def tryPopFront (q : BQ) : BQ × Option Val :=
  if q.frontLen > 0 then ((⟨q.front.tail, q.frontLen - 1, q.back, q.backLen⟩ : BQ).rebalance, q.front.head?)
  else if q.backLen > 0 then (⟨q.front, q.frontLen, [], 0⟩, q.back.head?)
  else (q, none)

/-- `tryPopBack` (`BQ:50-54`). -/
def tryPopBack (q : BQ) : BQ × Option Val :=
  if q.backLen > 0 then ((⟨q.front, q.frontLen, q.back.tail, q.backLen - 1⟩ : BQ).rebalance, q.back.head?)
  else if q.frontLen > 0 then (⟨[], 0, q.back, q.backLen⟩, q.front.head?)
  else (q, none)

/-- `reverse` (`BQ:56`). -/
def reverse (q : BQ) : BQ := ⟨q.back, q.backLen, q.front, q.frontLen⟩

/-- The elements in dequeue order (front first): not Cats Effect code, for statements. -/
def toList (q : BQ) : List Val := q.front ++ q.back.reverse

def toVal (q : BQ) : Val := .pair (listV q.front) (.pair (.nat q.frontLen) (.pair (listV q.back) (.nat q.backLen)))

def ofVal? : Val → Option BQ
  | .pair f (.pair (.nat fl) (.pair b (.nat bl))) =>
    match unlistV f, unlistV b with
    | some f, some b => some ⟨f, fl, b, bl⟩
    | _, _ => none
  | _ => none

end BQ

/-! ## Objects and state -/

/-- The object `new BoundedDequeue(capacity, state)` with variant `v`. -/
def objVal (cap s v : Nat) : Val := cloVal ns 100 [.nat cap, .ref s, .nat v]

/-- The closure id of an object (odd: library). -/
def objId (cap s v : Nat) : Nat := 2 * valToNat (objVal cap s v) + 1

/-- The fields `(cap, s, v)` of object id `o`. -/
def objOf? (o : Nat) : Option (Nat × Nat × Nat) :=
  if isLibId o then
    match (cloOfId o).bind ofCloVal with
    | some (120, 100, [.nat cap, .ref s, .nat v]) => some (cap, s, v)
    | _ => none
  else none

/-- `State(queue, size, takers, offerers)` (`D:274-278`). -/
structure St where
  queue : BQ
  size : Nat
  takers : List Nat
  offerers : List Nat
  deriving DecidableEq, Repr

def St.toVal (s : St) : Val :=
  .pair s.queue.toVal (.pair (.nat s.size)
    (.pair (listV (s.takers.map .deferred)) (listV (s.offerers.map .deferred))))

/-- `State.empty` (`D:281-282`). -/
def St.empty : St := { queue := BQ.empty, size := 0, takers := [], offerers := [] }

/-- Deferred ids of a list value. -/
def defIds (v : Val) : Option (List Nat) :=
  (unlistV v).bind fun l => l.mapM fun
    | .deferred d => some d
    | _ => none

def St.ofVal? : Val → Option St
  | .pair q (.pair (.nat n) (.pair t o)) =>
    match BQ.ofVal? q, defIds t, defIds o with
    | some q, some t, some o => some { queue := q, size := n, takers := t, offerers := o }
    | _, _, _ => none
  | _ => none

/-- `Option[A]` as a value. -/
def optV : Option Val → Val
  | some a => .some a
  | none => .none

/-- `ScalaQueue.filter(_ ne x)`. -/
def dropId (x : Nat) (l : List Nat) : List Nat := l.filter (· != x)

/-- `update` of `_offer`/`_tryOffer`: `_.pushFront(a)` (`fr`) or `_.pushBack(a)` (`D:126`, `:138`). -/
def push (fr : Bool) (q : BQ) (a : Val) : BQ := if fr then q.pushFront a else q.pushBack a

/-- `dequeue` of `_take`/`_tryTake`: `_.tryPopBack` (`bk`) or `_.tryPopFront` (`D:132`, `:144`). -/
def pop (bk : Bool) (q : BQ) : BQ × Option Val := if bk then q.tryPopBack else q.tryPopFront

/-! ## Operations (battery index) -/

/-- The public operations of a dequeue. -/
inductive DOp where
  /-- `offerBack(a)` / `offerFront(a)` (`fr`). -/
  | offer (fr : Bool) (a : Val)
  /-- `tryOfferBack(a)` / `tryOfferFront(a)`. -/
  | tryOffer (fr : Bool) (a : Val)
  /-- `takeBack` (`bk`) / `takeFront`. -/
  | take (bk : Bool)
  /-- `tryTakeBack` / `tryTakeFront`. -/
  | tryTake (bk : Bool)
  /-- `reverse`. -/
  | reverse
  /-- `size`. -/
  | size
  /-- `tryOfferBackN(l)` / `tryOfferFrontN(l)`. -/
  | tryOfferN (fr : Bool) (l : List Val)
  /-- `tryTakeBackN(maxN)` / `tryTakeFrontN(maxN)`; `n = 0` is `None`, else `Some(n)`. -/
  | tryTakeN (bk : Bool) (n : Nat)
  deriving DecidableEq, Repr

def b2n (b : Bool) : Nat := if b then 1 else 0

/-- The battery index of an operation; the factories `bounded` 14, `unbounded` 15. -/
def DOp.idx : DOp → Nat
  | .offer fr _ => b2n fr
  | .tryOffer fr _ => 2 + b2n fr
  | .take bk => 4 + b2n !bk
  | .tryTake bk => 6 + b2n !bk
  | .reverse => 8
  | .size => 9
  | .tryOfferN fr _ => 10 + b2n fr
  | .tryTakeN bk _ => 12 + b2n !bk

def idxBounded : Nat := 14
def idxUnbounded : Nat := 15

/-- The variant code of operation `i`, wrong kind `w` (0 raises, 1 hangs, 2 drops, 3 doubles). -/
def vcode (i w : Nat) : Nat := 4 * i + w + 1

/-- The fixed twin of CE-0120. -/
def vFixed : Nat := 50

/-- The fixed twin of CE-0121: `tryTake*N` runs its loop in `uncancelable`. -/
def vFixedTakeN : Nat := 70

def DOp.toVal : DOp → Val
  | .offer fr a => .pair (.nat 0) (.pair (.bool fr) a)
  | .tryOffer fr a => .pair (.nat 1) (.pair (.bool fr) a)
  | .take bk => .pair (.nat 2) (.bool bk)
  | .tryTake bk => .pair (.nat 3) (.bool bk)
  | .reverse => .nat 4
  | .size => .nat 5
  | .tryOfferN fr l => .pair (.nat 6) (.pair (.bool fr) (listV l))
  | .tryTakeN bk n => .pair (.nat 7) (.pair (.bool bk) (.nat n))

def DOp.ofVal? : Val → Option DOp
  | .pair (.nat 0) (.pair (.bool fr) a) => some (.offer fr a)
  | .pair (.nat 1) (.pair (.bool fr) a) => some (.tryOffer fr a)
  | .pair (.nat 2) (.bool bk) => some (.take bk)
  | .pair (.nat 3) (.bool bk) => some (.tryTake bk)
  | .nat 4 => some .reverse
  | .nat 5 => some .size
  | .pair (.nat 6) (.pair (.bool fr) l) => (unlistV l).map (.tryOfferN fr)
  | .pair (.nat 7) (.pair (.bool bk) (.nat n)) => some (.tryTakeN bk n)
  | _ => none

/-! ## Closures -/

/-- The lambdas. `o` is the dequeue object (`this`, a closure reference); `a` an element; `fr`
front (`pushFront`) or back; `bk` back (`tryPopBack`) or front; `w` an offerer `Deferred`; `t` a
taker `Deferred`; `m p` a poll; `d` a descriptor; `b` a value. -/
inductive DL where
  /-- `Ref.unsafe(x)` thunk of `IO.ref` (`IO.scala:1822`). -/
  | newRef (x : Val)
  /-- `new IODeferred` thunk of `IO.deferred` (`IO.scala:1824`). -/
  | newDeferred
  /-- `new BoundedDequeue(capacity, _)` (`D:73`), variant `v`. -/
  | mkObj (cap v : Nat)
  /-- `x => x` of `flatten`: build the term of descriptor `x`. -/
  | flattenK
  /-- `_ => fb` of `fa *> fb` (`fb` built before, descriptor `d`). -/
  | thenD (d : Val)
  /-- `_ => ()` of `void`. -/
  | voidK
  /-- `_ => b` of `as(b)`. -/
  | asK (b : Val)
  /-- `poll => F.deferred[Unit].flatMap {...}` of `_offer` (`D:156-157`). -/
  | offerBody (o : Nat) (a : Val) (fr : Bool)
  /-- `offerer => state.modify {...}.flatten` (`D:157-182`). -/
  | offerK (o : Nat) (a : Val) (fr : Bool) (m p : Nat)
  /-- The `modify` thunk of `_offer` (`D:158-182`). -/
  | offerMod (o : Nat) (a : Val) (fr : Bool) (w m p : Nat)
  /-- `_ => F.flatten(modify(f))` of `flatModify` in `_tryOffer` (`D:187`). -/
  | tryOfferBody (o : Nat) (a : Val) (fr : Bool)
  /-- The `modify` thunk of `_tryOffer` (`D:187-197`). -/
  | tryOfferMod (o : Nat) (a : Val) (fr : Bool)
  /-- `poll => F.deferred[Unit] flatMap {...}` of `_take` (`D:200-201`). -/
  | takeBody (o : Nat) (bk : Bool)
  /-- `taker => { val modificationF = ...; modificationF.flatten }` (`D:201-239`). -/
  | takeK (o : Nat) (bk : Bool) (m p : Nat)
  /-- The `modify` thunk of `_take` (`D:202-236`). -/
  | takeMod (o : Nat) (bk : Bool) (t m p : Nat)
  /-- `_ => F.flatten(modify(f))` of `flatModify` in `_tryTake` (`D:254`). -/
  | tryTakeBody (o : Nat) (bk : Bool)
  /-- The `modify` thunk of `_tryTake` (`D:254-266`). -/
  | tryTakeMod (o : Nat) (bk : Bool)
  /-- `SyncRef.get` thunk of `size` (`D:268`; `SyncRef.scala:30`). -/
  | getState (o : Nat)
  /-- `_.size` of `size` (`D:268`). -/
  | sizeK
  /-- The `modify` thunk of `cleanup` in `_take` (`D:215-223`). -/
  | cleanupTake (o t : Nat)
  /-- The `modify` thunk of `notifyNextTaker` (`D:242-250`). -/
  | notifyNext (o : Nat)
  /-- The `modify` thunk of `cleanup` in `_offer` (`D:169-178`). -/
  | cleanupOffer (o w : Nat)
  /-- The `update` thunk of `reverse` (`D:149-153`; `SyncRef.scala:65-73`). -/
  | reverseMod (o : Nat)
  /-- `{ case Some(a) => loop(i + 1, limit, a :: acc); case None => F.pure(acc.reverse) }` of
  `_tryTakeN` (`D:368-371`). -/
  | takeNK (o : Nat) (bk : Bool) (i limit : Nat) (acc : Val)
  /-- `if (_) tryOfferN(t) else F.pure(list)` of `_tryOfferN` (`D:496-499`): the recursion is the
  `QueueSink` default (`QK:57-58`). -/
  | offerNK (o : Nat) (t l : Val)
  /-- `if (_) tryOfferN(t, tryOffer) else F.pure(list)` of `QueueSink.tryOfferN` (`QK:67-71`),
  `tryOffer = tryOfferBack` (`D:490`). -/
  | sinkNK (o : Nat) (t l : Val)
  /-- Variant `50` only (fixed twin of CE-0120): `if (_) _tryOfferN(t)(_tryOffer) else F.pure(list)`. -/
  | fixedNK (o : Nat) (fr : Bool) (t l : Val)
  /-- Variant only: `d => d.get` of a new `Deferred` (never returns). -/
  | neverK
  /-- Variant only (doubles): `_ => <the operation again>`. -/
  | again (o : Nat) (op : Val)
  /-- Variant `70` only (fixed twin of CE-0121): `_ => loop(0, limit, Nil)` of
  `F.uncancelable(_ => _tryTakeN(_tryTake)(maxN))`. -/
  | fixedTakeNBody (o : Nat) (bk : Bool) (n : Nat)
  deriving DecidableEq, Repr

def DL.toVal : DL → Val
  | .newRef x => cloVal ns 0 [x]
  | .newDeferred => cloVal ns 1 []
  | .mkObj cap v => cloVal ns 2 [.nat cap, .nat v]
  | .flattenK => cloVal ns 3 []
  | .thenD d => cloVal ns 4 [d]
  | .voidK => cloVal ns 5 []
  | .asK b => cloVal ns 6 [b]
  | .offerBody o a fr => cloVal ns 10 [.fn o, a, .bool fr]
  | .offerK o a fr m p => cloVal ns 11 [.fn o, a, .bool fr, .poll m p]
  | .offerMod o a fr w m p => cloVal ns 12 [.fn o, a, .bool fr, .deferred w, .poll m p]
  | .tryOfferBody o a fr => cloVal ns 13 [.fn o, a, .bool fr]
  | .tryOfferMod o a fr => cloVal ns 14 [.fn o, a, .bool fr]
  | .takeBody o bk => cloVal ns 15 [.fn o, .bool bk]
  | .takeK o bk m p => cloVal ns 16 [.fn o, .bool bk, .poll m p]
  | .takeMod o bk t m p => cloVal ns 17 [.fn o, .bool bk, .deferred t, .poll m p]
  | .tryTakeBody o bk => cloVal ns 18 [.fn o, .bool bk]
  | .tryTakeMod o bk => cloVal ns 19 [.fn o, .bool bk]
  | .getState o => cloVal ns 20 [.fn o]
  | .sizeK => cloVal ns 21 []
  | .cleanupTake o t => cloVal ns 22 [.fn o, .deferred t]
  | .notifyNext o => cloVal ns 23 [.fn o]
  | .cleanupOffer o w => cloVal ns 24 [.fn o, .deferred w]
  | .reverseMod o => cloVal ns 25 [.fn o]
  | .takeNK o bk i limit acc => cloVal ns 26 [.fn o, .bool bk, .nat i, .nat limit, acc]
  | .offerNK o t l => cloVal ns 27 [.fn o, t, l]
  | .sinkNK o t l => cloVal ns 28 [.fn o, t, l]
  | .fixedNK o fr t l => cloVal ns 29 [.fn o, .bool fr, t, l]
  | .neverK => cloVal ns 30 []
  | .again o op => cloVal ns 31 [.fn o, op]
  | .fixedTakeNBody o bk n => cloVal ns 32 [.fn o, .bool bk, .nat n]

def DL.ofFields : Nat → List Val → Option DL
  | 0, [x] => some (.newRef x)
  | 1, [] => some .newDeferred
  | 2, [.nat cap, .nat v] => some (.mkObj cap v)
  | 3, [] => some .flattenK
  | 4, [d] => some (.thenD d)
  | 5, [] => some .voidK
  | 6, [b] => some (.asK b)
  | 10, [.fn o, a, .bool fr] => some (.offerBody o a fr)
  | 11, [.fn o, a, .bool fr, .poll m p] => some (.offerK o a fr m p)
  | 12, [.fn o, a, .bool fr, .deferred w, .poll m p] => some (.offerMod o a fr w m p)
  | 13, [.fn o, a, .bool fr] => some (.tryOfferBody o a fr)
  | 14, [.fn o, a, .bool fr] => some (.tryOfferMod o a fr)
  | 15, [.fn o, .bool bk] => some (.takeBody o bk)
  | 16, [.fn o, .bool bk, .poll m p] => some (.takeK o bk m p)
  | 17, [.fn o, .bool bk, .deferred t, .poll m p] => some (.takeMod o bk t m p)
  | 18, [.fn o, .bool bk] => some (.tryTakeBody o bk)
  | 19, [.fn o, .bool bk] => some (.tryTakeMod o bk)
  | 20, [.fn o] => some (.getState o)
  | 21, [] => some .sizeK
  | 22, [.fn o, .deferred t] => some (.cleanupTake o t)
  | 23, [.fn o] => some (.notifyNext o)
  | 24, [.fn o, .deferred w] => some (.cleanupOffer o w)
  | 25, [.fn o] => some (.reverseMod o)
  | 26, [.fn o, .bool bk, .nat i, .nat limit, acc] => some (.takeNK o bk i limit acc)
  | 27, [.fn o, t, l] => some (.offerNK o t l)
  | 28, [.fn o, t, l] => some (.sinkNK o t l)
  | 29, [.fn o, .bool fr, t, l] => some (.fixedNK o fr t l)
  | 30, [] => some .neverK
  | 31, [.fn o, op] => some (.again o op)
  | 32, [.fn o, .bool bk, .nat n] => some (.fixedTakeNBody o bk n)
  | _, _ => none

def DL.id (l : DL) : Nat := 2 * valToNat l.toVal + 1
def DL.fn (l : DL) : Fn := .user l.id

def DL.ofId? (id : Nat) : Option DL :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == ns then DL.ofFields tag fs else none
    | none => none
  else none

/-! ## Descriptors of `IO` values held in values (tags 120..) -/

/-- `F.unit`. -/
def dUnit : Val := cloVal ns 120 []
/-- `F.pure(v)`. -/
def dPure (v : Val) : Val := cloVal ns 121 [v]
/-- `d.complete(x).void`. -/
def dCompleteVoid (d : Nat) (x : Val) : Val := cloVal ns 122 [.deferred d, x]
/-- `d.complete(x).as(b)`. -/
def dCompleteAs (d : Nat) (x b : Val) : Val := cloVal ns 123 [.deferred d, x, b]
/-- `(poll(offerer.get) *> poll(_offer(a, update))).onCancel(cleanup.flatten)` (`D:181`). -/
def dOfferWait (o : Nat) (a : Val) (fr : Bool) (w m p : Nat) : Val :=
  cloVal ns 124 [.fn o, a, .bool fr, .deferred w, .poll m p]
/-- `await` (`D:225-226`). -/
def dAwait (o : Nat) (bk : Bool) (t m p : Nat) : Val := cloVal ns 126 [.fn o, .bool bk, .deferred t, .poll m p]
/-- `release.complete(()) *> await` (`D:232`). -/
def dReleaseAwait (o : Nat) (bk : Bool) (r t m p : Nat) : Val :=
  cloVal ns 127 [.fn o, .bool bk, .deferred r, .deferred t, .poll m p]
/-- `poll(_take(dequeue)).onCancel(notifyNextTaker.flatten)` (`D:225-226`, the strict argument of `*>`). -/
def dTakeAgain (o : Nat) (bk : Bool) (m p : Nat) : Val := cloVal ns 128 [.fn o, .bool bk, .poll m p]
/-- `poll(_offer(a, update))` (`D:181`, the strict argument of `*>`). -/
def dOfferAgain (o : Nat) (a : Val) (fr : Bool) (m p : Nat) : Val := cloVal ns 129 [.fn o, a, .bool fr, .poll m p]

/-! ## Terms -/

/-- `d.complete(x)` (`IODeferred.scala:62-69`). -/
def completeIO (d : Nat) (x : Val) : IO := .delay (.rt (.deferredComplete d x))

/-- `modify(f).flatten` with modify thunk `th`. -/
def modFlatten (th : DL) : IO := .flatMap (.delay th.fn) DL.flattenK.fn

/-- `_offer(a, update)` (`D:155-184`). -/
def offerIO (o : Nat) (fr : Bool) (a : Val) : IO := .uncancelable (DL.offerBody o a fr).fn

/-- `_tryOffer(update)` (`D:186-197`): `state.flatModify {...}`. -/
def tryOfferIO (o : Nat) (fr : Bool) (a : Val) : IO := .uncancelable (DL.tryOfferBody o a fr).fn

/-- `_take(dequeue)` (`D:199-240`). -/
def takeIO (o : Nat) (bk : Bool) : IO := .uncancelable (DL.takeBody o bk).fn

/-- `_tryTake(dequeue)` (`D:252-266`): `state.flatModify {...}`. -/
def tryTakeIO (o : Nat) (bk : Bool) : IO := .uncancelable (DL.tryTakeBody o bk).fn

/-- `size` (`D:268`): `state.get.map(_.size)`. -/
def sizeIO (o : Nat) : IO := .map (.delay (DL.getState o).fn) DL.sizeK.fn

/-- `reverse` (`D:149-153`): `state.update {...}`. -/
def reverseIO (o : Nat) : IO := .delay (DL.reverseMod o).fn

/-- `notifyNextTaker.flatten` (`D:226`, `D:242-250`). -/
def notifyNextIO (o : Nat) : IO := modFlatten (.notifyNext o)

/-- `loop(i, limit, acc)` of `_tryTakeN(_tryTake)` (`D:364-371`; the same code as `QS:61-68`). -/
def takeNLoopIO (o : Nat) (bk : Bool) (i limit : Nat) (acc : List Val) : IO :=
  if i ≥ limit then .pure (listV acc.reverse)
  else .flatMap (tryTakeIO o bk) (DL.takeNK o bk i limit (listV acc)).fn

/-- `_tryTakeN(_tryTake)(maxN)` (`D:359-377`): `maxN = None` (`n = 0`) is `loop(0, Int.MaxValue, Nil)`. -/
def tryTakeNIO (o : Nat) (bk : Bool) (n : Nat) : IO :=
  takeNLoopIO o bk 0 (if n == 0 then intMax else n) []

/-- `QueueSink.tryOfferN(list, tryOffer)` (`QK:64-72`) with `tryOffer = tryOfferBack` (`D:490`). -/
def sinkOfferNIO (o : Nat) (l : List Val) : IO :=
  match l with
  | [] => .pure (listV l)
  | h :: t => .flatMap (tryOfferIO o false h) (DL.sinkNK o (listV t) (listV l)).fn

/-- `_tryOfferN(list)(_tryOffer)` (`D:492-500`): the first element through `_tryOffer`; the recursion
is `tryOfferN(t)` (`offerNK`). Variant `50`: the recursion is `_tryOfferN(t)(_tryOffer)` (`fixedNK`). -/
def tryOfferNIO (o : Nat) (fr : Bool) (l : List Val) (fixed : Bool := false) : IO :=
  match l with
  | [] => .pure (listV l)
  | h :: t =>
    .flatMap (tryOfferIO o fr h)
      (if fixed then (DL.fixedNK o fr (listV t) (listV l)).fn else (DL.offerNK o (listV t) (listV l)).fn)

/-- The real program of an operation on object `o` (`fixed`: variant 50). -/
def opBase (o : Nat) (fixed : Bool) : DOp → IO
  | .offer fr a => offerIO o fr a
  | .tryOffer fr a => tryOfferIO o fr a
  | .take bk => takeIO o bk
  | .tryTake bk => tryTakeIO o bk
  | .reverse => reverseIO o
  | .size => sizeIO o
  | .tryOfferN fr l => tryOfferNIO o fr l fixed
  | .tryTakeN bk n => tryTakeNIO o bk n

/-- Variant only: a program that never returns (a new `Deferred`, then its `get`). -/
def neverIO : IO := .flatMap (.delay DL.newDeferred.fn) DL.neverK.fn

/-- Variant only: the operation without its effect (the honest drop). -/
def dropIO (o : Nat) : DOp → IO
  | .offer _ _ => .pure .unit
  | .tryOffer _ _ => .pure (.bool false)
  | .take _ => .pure (.nat 0)
  | .tryTake _ => .pure .none
  | .reverse => .pure .unit
  | .size => sizeIO o
  | .tryOfferN _ l => .pure (listV l)
  | .tryTakeN _ _ => .pure (listV [])

/-- The operation `op` of the dequeue object `o` (its variant applies; `v = 0`: Cats Effect). -/
def opIO (o : Nat) (op : DOp) : IO :=
  match objOf? o with
  | some (_, _, v) =>
    let i := op.idx
    if v == vcode i 0 then .error wrongErr
    else if v == vcode i 1 then neverIO
    else if v == vcode i 2 then dropIO o op
    else if v == vcode i 3 then .flatMap (opBase o false op) (DL.again o op.toVal).fn
    else if v == vFixedTakeN then
      match op with
      | .tryTakeN bk n => .uncancelable (DL.fixedTakeNBody o bk n).fn
      | _ => opBase o false op
    else opBase o (v == vFixed) op
  | none => .error illErr

/-- `Dequeue.bounded(capacity)` (`D:71-74`): `F.ref(State.empty).map(new BoundedDequeue(capacity, _))`
(`assertNonNegative` cannot fail for a `Nat`). `unb`: `unbounded` = `bounded(Int.MaxValue)` (`D:84-85`)
(battery index 15). -/
def newIO (cap : Nat) (v : Nat := 0) (unb : Bool := false) : IO :=
  let i := if unb then idxUnbounded else idxBounded
  if v == vcode i 0 then .error wrongErr
  else if v == vcode i 1 then neverIO
  else .map (.delay (DL.newRef St.empty.toVal).fn) (DL.mkObj (if unb then intMax else cap) v).fn

/-- `Dequeue.unbounded` (`D:84-85`). -/
def newUnboundedIO (v : Nat := 0) : IO := newIO intMax v true

/-- The `IO` of a descriptor (impossible shapes: a fatal model error). -/
def descIO (d : Val) : IO :=
  match ofCloVal d with
  | some (120, 120, []) => .pure .unit
  | some (120, 121, [v]) => .pure v
  | some (120, 122, [.deferred d, x]) => .map (completeIO d x) DL.voidK.fn
  | some (120, 123, [.deferred d, x, b]) => .map (completeIO d x) (DL.asK b).fn
  | some (120, 124, [.fn o, a, .bool fr, .deferred w, .poll m p]) =>
    .onCancel (.flatMap (IO.applyPoll (IO.deferredGetOf w none) m p) (DL.thenD (dOfferAgain o a fr m p)).fn)
      (modFlatten (.cleanupOffer o w))
  | some (120, 126, [.fn o, .bool bk, .deferred t, .poll m p]) =>
    .flatMap (.onCancel (IO.applyPoll (IO.deferredGetOf t none) m p) (modFlatten (.cleanupTake o t)))
      (DL.thenD (dTakeAgain o bk m p)).fn
  | some (120, 127, [.fn o, .bool bk, .deferred r, .deferred t, .poll m p]) =>
    .flatMap (completeIO r .unit) (DL.thenD (dAwait o bk t m p)).fn
  | some (120, 128, [.fn o, .bool bk, .poll m p]) => .onCancel (IO.applyPoll (takeIO o bk) m p) (notifyNextIO o)
  | some (120, 129, [.fn o, a, .bool fr, .poll m p]) => IO.applyPoll (offerIO o fr a) m p
  | _ => .error illErr

/-! ## The closures -/

private def ret (v : Val) (es : List UserEffect := []) : UserResult := { effects := es, out := .ret v }
private def prog (p : IO) : UserResult := { out := .prog p }
def illTyped : UserResult := { out := .throw illErr }

/-- The object `o` and its state in view `v`: `(cap, s, st)`. -/
def stateOf (v : View) (o : Nat) : Option (Nat × Nat × St) :=
  match objOf? o with
  | some (cap, s, _) =>
    match v.refs[s]? with
    | some x => (St.ofVal? x).map fun st => (cap, s, st)
    | none => none
  | none => none

/-- `ar.compareAndSet(c, u)` succeeded: write `u`, return descriptor `d`. -/
def modRet (s : Nat) (u : St) (d : Val) : UserResult := ret d [.writeRef s u.toVal]

/-- Run one closure on `arg` with view `v`. -/
def call (l : DL) (arg : Val) (v : View) : UserResult :=
  match l with
  | .newRef x => ret (.ref v.refs.length) [.allocRef x]
  | .newDeferred => { effects := [.allocDeferred], out := .ret (.deferred v.deferreds.length) }
  | .mkObj cap w =>
    match arg with
    | .ref s => ret (.fn (objId cap s w))
    | _ => illTyped
  | .flattenK => prog (descIO arg)
  | .thenD d => prog (descIO d)
  | .voidK => ret .unit
  | .asK b => ret b
  -- `_offer(a, update)` (`D:155-184`)
  | .offerBody o a fr =>
    match arg with
    | .poll m p => prog (.flatMap (.delay DL.newDeferred.fn) (DL.offerK o a fr m p).fn)
    | _ => illTyped
  | .offerK o a fr m p =>
    match arg with
    | .deferred w => prog (modFlatten (.offerMod o a fr w m p))
    | _ => illTyped
  | .offerMod o a fr w m p =>
    match stateOf v o with
    | some (cap, s, st) =>
      match st.takers with
      -- `takers.nonEmpty` (`D:159-161`)
      | t :: rest =>
        modRet s { st with queue := push fr st.queue a, size := st.size + 1, takers := rest } (dCompleteVoid t .unit)
      | [] =>
        -- `size < capacity` (`D:163-164`)
        if st.size < cap then modRet s { st with queue := push fr st.queue a, size := st.size + 1 } dUnit
        -- (`D:166-181`)
        else modRet s { st with offerers := st.offerers ++ [w] } (dOfferWait o a fr w m p)
    | none => illTyped
  -- `_tryOffer(update)` (`D:186-197`)
  | .tryOfferBody o a fr => prog (modFlatten (.tryOfferMod o a fr))
  | .tryOfferMod o a fr =>
    match stateOf v o with
    | some (cap, s, st) =>
      match st.takers with
      | t :: rest =>
        modRet s { st with queue := push fr st.queue a, size := st.size + 1, takers := rest }
          (dCompleteAs t .unit (.bool true))
      | [] =>
        if st.size < cap then
          modRet s { st with queue := push fr st.queue a, size := st.size + 1 } (dPure (.bool true))
        else modRet s st (dPure (.bool false))
    | none => illTyped
  -- `_take(dequeue)` (`D:199-240`)
  | .takeBody o bk =>
    match arg with
    | .poll m p => prog (.flatMap (.delay DL.newDeferred.fn) (DL.takeK o bk m p).fn)
    | _ => illTyped
  | .takeK o bk m p =>
    match arg with
    | .deferred t => prog (modFlatten (.takeMod o bk t m p))
    | _ => illTyped
  | .takeMod o bk t m p =>
    match stateOf v o with
    | some (_, s, st) =>
      if st.queue.nonEmpty then
        let (rest, ma) := pop bk st.queue
        match ma, st.offerers with
        -- `queue.nonEmpty && offerers.isEmpty` (`D:203-206`)
        | some a, [] => modRet s { st with queue := rest, size := st.size - 1 } (dPure a)
        -- `queue.nonEmpty` (`D:208-212`)
        | some a, r :: tail =>
          modRet s { st with queue := rest, size := st.size - 1, offerers := tail } (dCompleteAs r .unit a)
        -- `ma.get` of `None` (unreachable)
        | none, _ => { out := .throw noSuchErr }
      else
        -- (`D:214-235`)
        match st.offerers with
        | [] => modRet s { st with takers := st.takers ++ [t] } (dAwait o bk t m p)
        | r :: rest => modRet s { st with takers := st.takers ++ [t], offerers := rest } (dReleaseAwait o bk r t m p)
    | none => illTyped
  -- `_tryTake(dequeue)` (`D:252-266`)
  | .tryTakeBody o bk => prog (modFlatten (.tryTakeMod o bk))
  | .tryTakeMod o bk =>
    match stateOf v o with
    | some (_, s, st) =>
      if st.queue.nonEmpty then
        let (rest, ma) := pop bk st.queue
        match st.offerers with
        | [] => modRet s { st with queue := rest, size := st.size - 1 } (dPure (optV ma))
        | r :: tail =>
          modRet s { st with queue := rest, size := st.size - 1, offerers := tail } (dCompleteAs r .unit (optV ma))
      else modRet s st (dPure .none)
    | none => illTyped
  -- `size` (`D:268`)
  | .getState o =>
    match objOf? o with
    | some (_, s, _) => ret (v.refs.getD s .unit)
    | none => illTyped
  | .sizeK =>
    match St.ofVal? arg with
    | some st => ret (.nat st.size)
    | none => illTyped
  -- `cleanup` of `_take` (`D:215-223`)
  | .cleanupTake o t =>
    match stateOf v o with
    | some (_, s, st) =>
      match dropId t st.takers with
      | [] => modRet s { st with takers := [] } dUnit
      | t2 :: rest => modRet s { st with takers := rest } (dCompleteVoid t2 .unit)
    | none => illTyped
  -- `notifyNextTaker` (`D:242-250`)
  | .notifyNext o =>
    match stateOf v o with
    | some (_, s, st) =>
      match st.takers with
      | [] => modRet s st dUnit
      | t :: rest => modRet s { st with takers := rest } (dCompleteVoid t .unit)
    | none => illTyped
  -- `cleanup` of `_offer` (`D:169-178`)
  | .cleanupOffer o w =>
    match stateOf v o with
    | some (_, s, st) =>
      match dropId w st.offerers with
      | [] => modRet s { st with offerers := [] } dUnit
      | w2 :: rest => modRet s { st with offerers := rest } (dCompleteVoid w2 .unit)
    | none => illTyped
  -- `reverse` (`D:149-153`): one `update` thunk, returns `()`
  | .reverseMod o =>
    match stateOf v o with
    | some (_, s, st) => ret .unit [.writeRef s { st with queue := st.queue.reverse }.toVal]
    | none => illTyped
  -- `_tryTakeN` loop (`D:368-371`)
  | .takeNK o bk i limit acc =>
    match arg, unlistV acc with
    | .some a, some acc => prog (takeNLoopIO o bk (i + 1) limit (a :: acc))
    | .none, some acc => prog (.pure (listV acc.reverse))
    | _, _ => illTyped
  -- `_tryOfferN`: `ifM(tryOfferN(t), F.pure(list))` (`D:496-499`)
  | .offerNK o t l =>
    match arg, unlistV t with
    | .bool true, some t => prog (sinkOfferNIO o t)
    | .bool false, _ => prog (.pure l)
    | _, _ => illTyped
  -- `QueueSink.tryOfferN`: `ifM(tryOfferN(t, tryOffer), F.pure(list))` (`QK:67-71`)
  | .sinkNK o t l =>
    match arg, unlistV t with
    | .bool true, some t => prog (sinkOfferNIO o t)
    | .bool false, _ => prog (.pure l)
    | _, _ => illTyped
  -- variant 50 (fixed twin)
  | .fixedNK o fr t l =>
    match arg, unlistV t with
    | .bool true, some t => prog (tryOfferNIO o fr t true)
    | .bool false, _ => prog (.pure l)
    | _, _ => illTyped
  | .neverK =>
    match arg with
    | .deferred d => prog (IO.deferredGetOf d (v.deferred d))
    | _ => illTyped
  | .again o op =>
    match DOp.ofVal? op with
    | some op => prog (opBase o false op)
    | none => illTyped
  | .fixedTakeNBody o bk n => prog (tryTakeNIO o bk n)

/-- Run closure id `id`: a `DL` closure, or a dequeue object (`objCallErr`). -/
def call? (id : Nat) (arg : Val) (v : View) : Option UserResult :=
  match DL.ofId? id with
  | some l => some (call l arg v)
  | none =>
    match objOf? id with
    | some _ => some { out := .throw objCallErr }
    | none => none

/-- The environment of a program that uses dequeues, with user code `u` for the other ids. -/
def env (u : UserEnv) : UserEnv where
  call id arg refs := ((call? id arg { refs }).getD (u.callV id arg { refs }))
  callV id arg v := ((call? id arg v).getD (u.callV id arg v))

end CatsEffectInLean.Std.Dequeue
