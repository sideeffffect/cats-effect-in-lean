import CatsEffectInLean.Std.Dequeue

/-!
# `std.PQueue`: `BinomialHeap` and `PQueueImpl` (mirror; Phase 7, track D)

`P` = `std/shared/src/main/scala/cats/effect/std/PQueue.scala`, `BH` =
`std/shared/src/main/scala/cats/effect/std/internal/BinomialHeap.scala`, `QK` = `QueueSink.scala`,
`QS` = `QueueSource.scala`, all at `v3.7.1`.

`PQueue.bounded[F, A](capacity)` takes a `Concurrent[F]` and an `Order[A]`; with `F = IO` the
instance is `IO.asyncForIO`. One implementation, `PQueueImpl` (`P:70-175`); `unbounded` is
`bounded(Int.MaxValue)` (`P:67-68`). The `F = IO` facts are those of `Std/Dequeue.lean` and
`Std/QueueConcurrent.lean`.

Differences to `Dequeue` (`D:199-240`) and `Queue.AbstractQueue` (`Queue.scala:429-482`), the twins:

* `take` is a `val` (`P:119-156`); its wait is `(poll(taker.get) *> poll(take)).onCancel(cleanup.flatten)`
  (`P:144`): one `onCancel` around both polls, no `notifyNextTaker`.
* Like `Dequeue`, `take` and `tryTake` release an offerer whenever the heap is not empty and an
  offerer waits (`P:127-130`, `:164-167`), and `bounded(0)` is allowed (`P:210-214`).

## The order

`Order[A]` is user code. It is a parameter `le` (`Ord.lteqv`, the only method that the heap calls:
`BH:110`, `:140`). It is called inside the `modify` functions (pure Scala code, no `IO` step). An
`Order` that throws is outside the model (`P:28-31`: "Assumes an `Order` instance is in scope"; a
lawful `Order` is total). The statements that need a lawful order state it as a hypothesis.

## `BinomialHeap` (`BH:36-145`)

Pure data. A tree `BinomialTree(rank, value, children)` is the value `pair (nat rank) (pair value
(listV children))`; a heap is the list of its trees. `BH.*` below mirror the methods line by line.
`merge` is written as two structural recursions (`merge` on `lhs`, `mergeR` on `rhs`) with the same
cases in the same order. `min` of the empty list throws `AssertionError` (`BH:112`); `take` calls it
only on a non-empty list.

## Variants (decision 63 battery; not Cats Effect code)

As `Std/Dequeue.lean`: operation `i` (`POp.idx`) with `v = vcode i w` raises, never returns, drops
(the honest drop: `offer` does nothing, `tryOffer` answers `false`, `take` answers `0`, `tryTake`
answers `None`, `tryOfferN` answers the list, `tryTakeN` answers `[]`) or runs twice. Variant `70`
(`vFixedTakeN`): the fixed twin of CE-0121 (`tryTakeN` runs the `QueueSource.tryTakeN` loop in
`F.uncancelable(_ => ...)`, the `possible_fix` of `bugs/CE-0121.yaml`).
-/

namespace CatsEffectInLean.Std.PQueue

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Std.Dequeue (intMax illErr optV dropId defIds vcode b2n)

/-- The namespace of these closures (track D: 120..129). -/
def ns : Nat := 122

/-- A call of a priority queue object as a function (not possible in Scala). -/
def objCallErr : Err := { code := 12200002 }

/-- The error of a wrong variant that raises (not Cats Effect code). -/
def wrongErr : Err := { code := 12200001 }

/-- `AssertionError` of `min` on an empty list (`BH:112`; unreachable). -/
def assertErr : Err := { code := 12200003 }

/-! ## `BinomialHeap` (`BH:36-145`) -/

namespace BH

/-- `BinomialTree(rank, value, children)` (`BH:131-134`). -/
def tree (rank : Nat) (value : Val) (children : List Val) : Val := .pair (.nat rank) (.pair value (listV children))

def rank : Val → Nat
  | .pair (.nat r) _ => r
  | _ => 0

def value : Val → Val
  | .pair _ (.pair x _) => x
  | _ => .unit

def children : Val → List Val
  | .pair _ (.pair _ cs) => (unlistV cs).getD []
  | _ => []

/-- `link(other)` (`BH:139-143`). -/
def link (le : Val → Val → Bool) (t other : Val) : Val :=
  if le (value t) (value other) then tree (rank t + 1) (value t) (other :: children t)
  else tree (rank t + 1) (value other) (t :: children other)

/-- `insert(tree, trees)` (`BH:75-85`). -/
def insertT (le : Val → Val → Bool) (t : Val) : List Val → List Val
  | [] => [t]
  | l@(t1 :: ts) => if rank t < rank t1 then t :: l else insertT le (link le t t1) ts

/-- `merge(lhs, rhs)` (`BH:90-100`), for a non-empty `lhs = t1 :: ts1` (`mergeTs1` = `merge(ts1, _)`):
the recursion on `rhs`. -/
def mergeR (le : Val → Val → Bool) (t1 : Val) (ts1 : List Val) (mergeTs1 : List Val → List Val) :
    List Val → List Val
  -- `case (ts, Nil) => ts` (`BH:95`)
  | [] => t1 :: ts1
  | l2@(t2 :: ts2) =>
    if rank t1 < rank t2 then t1 :: mergeTs1 l2
    else if rank t2 < rank t1 then t2 :: mergeR le t1 ts1 mergeTs1 ts2
    else insertT le (link le t1 t2) (mergeTs1 ts2)

/-- `merge(lhs, rhs)` (`BH:90-100`). -/
def merge (le : Val → Val → Bool) : List Val → List Val → List Val
  -- `case (Nil, ts) => ts` (`BH:94`)
  | [], rhs => rhs
  | t1 :: ts1, rhs => mergeR le t1 ts1 (merge le ts1) rhs

/-- `min(trees)` of `take` (`BH:105-113`); `none` = `AssertionError` (empty list). -/
def min (le : Val → Val → Bool) : List Val → Option (Val × List Val)
  | [t] => some (t, [])
  | t :: ts =>
    match min le ts with
    | some (t1, ts1) => if le (value t) (value t1) then some (t, ts) else some (t1, t :: ts1)
    | none => none
  | [] => none

/-- `BinomialHeap.take(trees)` (`BH:102-123`); `none` = `AssertionError`. -/
def takeT (le : Val → Val → Bool) (trees : List Val) : Option (List Val × Option Val) :=
  match trees with
  | [] => some ([], none)
  | l =>
    match min le l with
    | some (t, ts) => some (merge le (children t).reverse ts, some (value t))
    | none => none

/-- `heap.insert(a)` (`BH:44-47`). -/
def insert (le : Val → Val → Bool) (h : List Val) (a : Val) : List Val := insertT le (tree 0 a []) h

end BH

/-! ## Objects and state -/

/-- The object `new PQueueImpl[F, A](ref, capacity) { ... }` with variant `v`. -/
def objVal (cap s v : Nat) : Val := cloVal ns 100 [.nat cap, .ref s, .nat v]

def objId (cap s v : Nat) : Nat := 2 * valToNat (objVal cap s v) + 1

def objOf? (o : Nat) : Option (Nat × Nat × Nat) :=
  if isLibId o then
    match (cloOfId o).bind ofCloVal with
    | some (122, 100, [.nat cap, .ref s, .nat v]) => some (cap, s, v)
    | _ => none
  else none

/-- `State(heap, size, takers, offerers)` (`P:177-181`). -/
structure St where
  heap : List Val
  size : Nat
  takers : List Nat
  offerers : List Nat
  deriving DecidableEq, Repr

def St.toVal (s : St) : Val :=
  .pair (listV s.heap) (.pair (.nat s.size)
    (.pair (listV (s.takers.map .deferred)) (listV (s.offerers.map .deferred))))

/-- `State.empty` (`P:184-190`). -/
def St.empty : St := { heap := [], size := 0, takers := [], offerers := [] }

def St.ofVal? : Val → Option St
  | .pair h (.pair (.nat n) (.pair t o)) =>
    match unlistV h, defIds t, defIds o with
    | some h, some t, some o => some { heap := h, size := n, takers := t, offerers := o }
    | _, _, _ => none
  | _ => none

/-! ## Operations -/

inductive POp where
  | offer (a : Val)
  | tryOffer (a : Val)
  | take
  | tryTake
  | size
  /-- `tryOfferN(l)` (`P:267-268`). -/
  | tryOfferN (l : List Val)
  /-- `tryTakeN(maxN)` (`P:233-234`); `n = 0` is `None`. -/
  | tryTakeN (n : Nat)
  deriving DecidableEq, Repr

/-- The battery index; the factories `bounded` 7, `unbounded` 8. -/
def POp.idx : POp → Nat
  | .offer _ => 0 | .tryOffer _ => 1 | .take => 2 | .tryTake => 3 | .size => 4
  | .tryOfferN _ => 5 | .tryTakeN _ => 6

def idxBounded : Nat := 7
def idxUnbounded : Nat := 8

def POp.toVal : POp → Val
  | .offer a => .pair (.nat 0) a
  | .tryOffer a => .pair (.nat 1) a
  | .take => .nat 2
  | .tryTake => .nat 3
  | .size => .nat 4
  | .tryOfferN l => .pair (.nat 5) (listV l)
  | .tryTakeN n => .pair (.nat 6) (.nat n)

def POp.ofVal? : Val → Option POp
  | .pair (.nat 0) a => some (.offer a)
  | .pair (.nat 1) a => some (.tryOffer a)
  | .nat 2 => some .take
  | .nat 3 => some .tryTake
  | .nat 4 => some .size
  | .pair (.nat 5) l => (unlistV l).map .tryOfferN
  | .pair (.nat 6) (.nat n) => some (.tryTakeN n)
  | _ => none

/-! ## Closures -/

inductive PL where
  | newRef (x : Val)
  | newDeferred
  /-- `ref => new PQueueImpl[F, A](ref, capacity) {...}` (`P:60-64`), variant `v`. -/
  | mkObj (cap v : Nat)
  | flattenK
  | thenD (d : Val)
  | voidK
  | asK (b : Val)
  /-- `poll => F.deferred[Unit].flatMap {...}` of `offer` (`P:76-77`). -/
  | offerBody (o : Nat) (a : Val)
  /-- `offerer => ref.modify {...}.flatten` (`P:77-104`). -/
  | offerK (o : Nat) (a : Val) (m p : Nat)
  /-- The `modify` thunk of `offer` (`P:78-103`). -/
  | offerMod (o : Nat) (a : Val) (w m p : Nat)
  /-- `_ => F.flatten(modify(f))` of `flatModify` in `tryOffer` (`P:108`). -/
  | tryOfferBody (o : Nat) (a : Val)
  /-- The `modify` thunk of `tryOffer` (`P:108-117`). -/
  | tryOfferMod (o : Nat) (a : Val)
  /-- `poll => F.deferred[Unit] flatMap {...}` of `take` (`P:120-121`). -/
  | takeBody (o : Nat)
  /-- `taker => ref.modify {...}.flatten` (`P:121-155`). -/
  | takeK (o m p : Nat)
  /-- The `modify` thunk of `take` (`P:122-154`). -/
  | takeMod (o t m p : Nat)
  /-- `_ => F.flatten(modify(f))` of `flatModify` in `tryTake` (`P:159`). -/
  | tryTakeBody (o : Nat)
  /-- The `modify` thunk of `tryTake` (`P:159-171`). -/
  | tryTakeMod (o : Nat)
  /-- `ref.get` thunk of `size` (`P:173-174`). -/
  | getState (o : Nat)
  | sizeK
  /-- The `modify` thunk of `cleanup` in `take` (`P:133-142`). -/
  | cleanupTake (o t : Nat)
  /-- The `modify` thunk of `cleanup` in `offer` (`P:89-98`). -/
  | cleanupOffer (o w : Nat)
  /-- `{ case Some(a) => loop(i + 1, limit, a :: acc); case None => F.pure(acc.reverse) }`
  (`QS:66-69`). -/
  | takeNK (o i limit : Nat) (acc : Val)
  /-- `if (_) tryOfferN(t, tryOffer) else F.pure(list)` (`QK:67-71`). -/
  | sinkNK (o : Nat) (t l : Val)
  | neverK
  | again (o : Nat) (op : Val)
  /-- Variant `70` only (fixed twin of CE-0121): `_ => loop(0, limit, Nil)` of
  `F.uncancelable(_ => QueueSource.tryTakeN(maxN, tryTake))`. -/
  | fixedTakeNBody (o n : Nat)
  deriving DecidableEq, Repr

def PL.toVal : PL → Val
  | .newRef x => cloVal ns 0 [x]
  | .newDeferred => cloVal ns 1 []
  | .mkObj cap v => cloVal ns 2 [.nat cap, .nat v]
  | .flattenK => cloVal ns 3 []
  | .thenD d => cloVal ns 4 [d]
  | .voidK => cloVal ns 5 []
  | .asK b => cloVal ns 6 [b]
  | .offerBody o a => cloVal ns 10 [.fn o, a]
  | .offerK o a m p => cloVal ns 11 [.fn o, a, .poll m p]
  | .offerMod o a w m p => cloVal ns 12 [.fn o, a, .deferred w, .poll m p]
  | .tryOfferBody o a => cloVal ns 13 [.fn o, a]
  | .tryOfferMod o a => cloVal ns 14 [.fn o, a]
  | .takeBody o => cloVal ns 15 [.fn o]
  | .takeK o m p => cloVal ns 16 [.fn o, .poll m p]
  | .takeMod o t m p => cloVal ns 17 [.fn o, .deferred t, .poll m p]
  | .tryTakeBody o => cloVal ns 18 [.fn o]
  | .tryTakeMod o => cloVal ns 19 [.fn o]
  | .getState o => cloVal ns 20 [.fn o]
  | .sizeK => cloVal ns 21 []
  | .cleanupTake o t => cloVal ns 22 [.fn o, .deferred t]
  | .cleanupOffer o w => cloVal ns 24 [.fn o, .deferred w]
  | .takeNK o i limit acc => cloVal ns 26 [.fn o, .nat i, .nat limit, acc]
  | .sinkNK o t l => cloVal ns 28 [.fn o, t, l]
  | .neverK => cloVal ns 30 []
  | .again o op => cloVal ns 31 [.fn o, op]
  | .fixedTakeNBody o n => cloVal ns 32 [.fn o, .nat n]

def PL.ofFields : Nat → List Val → Option PL
  | 0, [x] => some (.newRef x)
  | 1, [] => some .newDeferred
  | 2, [.nat cap, .nat v] => some (.mkObj cap v)
  | 3, [] => some .flattenK
  | 4, [d] => some (.thenD d)
  | 5, [] => some .voidK
  | 6, [b] => some (.asK b)
  | 10, [.fn o, a] => some (.offerBody o a)
  | 11, [.fn o, a, .poll m p] => some (.offerK o a m p)
  | 12, [.fn o, a, .deferred w, .poll m p] => some (.offerMod o a w m p)
  | 13, [.fn o, a] => some (.tryOfferBody o a)
  | 14, [.fn o, a] => some (.tryOfferMod o a)
  | 15, [.fn o] => some (.takeBody o)
  | 16, [.fn o, .poll m p] => some (.takeK o m p)
  | 17, [.fn o, .deferred t, .poll m p] => some (.takeMod o t m p)
  | 18, [.fn o] => some (.tryTakeBody o)
  | 19, [.fn o] => some (.tryTakeMod o)
  | 20, [.fn o] => some (.getState o)
  | 21, [] => some .sizeK
  | 22, [.fn o, .deferred t] => some (.cleanupTake o t)
  | 24, [.fn o, .deferred w] => some (.cleanupOffer o w)
  | 26, [.fn o, .nat i, .nat limit, acc] => some (.takeNK o i limit acc)
  | 28, [.fn o, t, l] => some (.sinkNK o t l)
  | 30, [] => some .neverK
  | 31, [.fn o, op] => some (.again o op)
  | 32, [.fn o, .nat n] => some (.fixedTakeNBody o n)
  | _, _ => none

def PL.id (l : PL) : Nat := 2 * valToNat l.toVal + 1
def PL.fn (l : PL) : Fn := .user l.id

def PL.ofId? (id : Nat) : Option PL :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == ns then PL.ofFields tag fs else none
    | none => none
  else none

/-! ## Descriptors (tags 120..) -/

def dUnit : Val := cloVal ns 120 []
def dPure (v : Val) : Val := cloVal ns 121 [v]
def dCompleteVoid (d : Nat) (x : Val) : Val := cloVal ns 122 [.deferred d, x]
def dCompleteAs (d : Nat) (x b : Val) : Val := cloVal ns 123 [.deferred d, x, b]
/-- `(poll(offerer.get) *> poll(offer(a))).onCancel(cleanup.flatten)` (`P:101`). -/
def dOfferWait (o : Nat) (a : Val) (w m p : Nat) : Val := cloVal ns 124 [.fn o, a, .deferred w, .poll m p]
/-- `await` = `(poll(taker.get) *> poll(take)).onCancel(cleanup.flatten)` (`P:144`). -/
def dAwait (o t m p : Nat) : Val := cloVal ns 126 [.fn o, .deferred t, .poll m p]
/-- `release.complete(()) *> await` (`P:150`). -/
def dReleaseAwait (o r t m p : Nat) : Val := cloVal ns 127 [.fn o, .deferred r, .deferred t, .poll m p]
/-- `poll(take)` (`P:144`, the strict argument of `*>`). -/
def dTakeAgain (o m p : Nat) : Val := cloVal ns 128 [.fn o, .poll m p]
/-- `poll(offer(a))` (`P:101`, the strict argument of `*>`). -/
def dOfferAgain (o : Nat) (a : Val) (m p : Nat) : Val := cloVal ns 129 [.fn o, a, .poll m p]

/-! ## Terms -/

def completeIO (d : Nat) (x : Val) : IO := .delay (.rt (.deferredComplete d x))

def modFlatten (th : PL) : IO := .flatMap (.delay th.fn) PL.flattenK.fn

/-- `offer(a)` (`P:75-105`). -/
def offerIO (o : Nat) (a : Val) : IO := .uncancelable (PL.offerBody o a).fn

/-- `tryOffer(a)` (`P:107-117`). -/
def tryOfferIO (o : Nat) (a : Val) : IO := .uncancelable (PL.tryOfferBody o a).fn

/-- `take` (`P:119-156`), a `val`. -/
def takeIO (o : Nat) : IO := .uncancelable (PL.takeBody o).fn

/-- `tryTake` (`P:158-171`), a `val`. -/
def tryTakeIO (o : Nat) : IO := .uncancelable (PL.tryTakeBody o).fn

/-- `size` (`P:173-174`). -/
def sizeIO (o : Nat) : IO := .map (.delay (PL.getState o).fn) PL.sizeK.fn

/-- `loop(i, limit, acc)` of `QueueSource.tryTakeN(maxN, tryTake)` (`QS:61-68`). -/
def takeNLoopIO (o i limit : Nat) (acc : List Val) : IO :=
  if i ≥ limit then .pure (listV acc.reverse)
  else .flatMap (tryTakeIO o) (PL.takeNK o i limit (listV acc)).fn

/-- `tryTakeN(maxN)` = `QueueSource.tryTakeN(maxN, tryTake)` (`P:233-234`, `QS:58-75`). -/
def tryTakeNIO (o n : Nat) : IO := takeNLoopIO o 0 (if n == 0 then intMax else n) []

/-- `tryOfferN(list)` = `QueueSink.tryOfferN(list, tryOffer)` (`P:267-268`, `QK:64-72`). -/
def tryOfferNIO (o : Nat) (l : List Val) : IO :=
  match l with
  | [] => .pure (listV l)
  | h :: t => .flatMap (tryOfferIO o h) (PL.sinkNK o (listV t) (listV l)).fn

def opBase (o : Nat) : POp → IO
  | .offer a => offerIO o a
  | .tryOffer a => tryOfferIO o a
  | .take => takeIO o
  | .tryTake => tryTakeIO o
  | .size => sizeIO o
  | .tryOfferN l => tryOfferNIO o l
  | .tryTakeN n => tryTakeNIO o n

def neverIO : IO := .flatMap (.delay PL.newDeferred.fn) PL.neverK.fn

def dropIO (o : Nat) : POp → IO
  | .offer _ => .pure .unit
  | .tryOffer _ => .pure (.bool false)
  | .take => .pure (.nat 0)
  | .tryTake => .pure .none
  | .size => sizeIO o
  | .tryOfferN l => .pure (listV l)
  | .tryTakeN _ => .pure (listV [])

/-- The operation `op` of the priority queue object `o` (its variant applies). -/
def opIO (o : Nat) (op : POp) : IO :=
  match objOf? o with
  | some (_, _, v) =>
    let i := op.idx
    if v == vcode i 0 then .error wrongErr
    else if v == vcode i 1 then neverIO
    else if v == vcode i 2 then dropIO o op
    else if v == vcode i 3 then .flatMap (opBase o op) (PL.again o op.toVal).fn
    else if v == CatsEffectInLean.Std.Dequeue.vFixedTakeN then
      match op with
      | .tryTakeN n => .uncancelable (PL.fixedTakeNBody o n).fn
      | _ => opBase o op
    else opBase o op
  | none => .error illErr

/-- `PQueue.bounded(capacity)` (`P:57-65`); `unb`: `unbounded` = `bounded(Int.MaxValue)` (`P:67-68`). -/
def newIO (cap : Nat) (v : Nat := 0) (unb : Bool := false) : IO :=
  let i := if unb then idxUnbounded else idxBounded
  if v == vcode i 0 then .error wrongErr
  else if v == vcode i 1 then neverIO
  else .map (.delay (PL.newRef St.empty.toVal).fn) (PL.mkObj (if unb then intMax else cap) v).fn

def newUnboundedIO (v : Nat := 0) : IO := newIO intMax v true

def descIO (d : Val) : IO :=
  match ofCloVal d with
  | some (122, 120, []) => .pure .unit
  | some (122, 121, [v]) => .pure v
  | some (122, 122, [.deferred d, x]) => .map (completeIO d x) PL.voidK.fn
  | some (122, 123, [.deferred d, x, b]) => .map (completeIO d x) (PL.asK b).fn
  | some (122, 124, [.fn o, a, .deferred w, .poll m p]) =>
    .onCancel (.flatMap (IO.applyPoll (IO.deferredGetOf w none) m p) (PL.thenD (dOfferAgain o a m p)).fn)
      (modFlatten (.cleanupOffer o w))
  | some (122, 126, [.fn o, .deferred t, .poll m p]) =>
    .onCancel (.flatMap (IO.applyPoll (IO.deferredGetOf t none) m p) (PL.thenD (dTakeAgain o m p)).fn)
      (modFlatten (.cleanupTake o t))
  | some (122, 127, [.fn o, .deferred r, .deferred t, .poll m p]) =>
    .flatMap (completeIO r .unit) (PL.thenD (dAwait o t m p)).fn
  | some (122, 128, [.fn o, .poll m p]) => IO.applyPoll (takeIO o) m p
  | some (122, 129, [.fn o, a, .poll m p]) => IO.applyPoll (offerIO o a) m p
  | _ => .error illErr

/-! ## The closures -/

private def ret (v : Val) (es : List UserEffect := []) : UserResult := { effects := es, out := .ret v }
private def prog (p : IO) : UserResult := { out := .prog p }
def illTyped : UserResult := { out := .throw illErr }

def stateOf (v : View) (o : Nat) : Option (Nat × Nat × St) :=
  match objOf? o with
  | some (cap, s, _) =>
    match v.refs[s]? with
    | some x => (St.ofVal? x).map fun st => (cap, s, st)
    | none => none
  | none => none

def modRet (s : Nat) (u : St) (d : Val) : UserResult := ret d [.writeRef s u.toVal]

/-- Run one closure on `arg` with view `v`; `le` is `Ord.lteqv`. -/
def call (le : Val → Val → Bool) (l : PL) (arg : Val) (v : View) : UserResult :=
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
  -- `offer(a)` (`P:75-105`)
  | .offerBody o a =>
    match arg with
    | .poll m p => prog (.flatMap (.delay PL.newDeferred.fn) (PL.offerK o a m p).fn)
    | _ => illTyped
  | .offerK o a m p =>
    match arg with
    | .deferred w => prog (modFlatten (.offerMod o a w m p))
    | _ => illTyped
  | .offerMod o a w m p =>
    match stateOf v o with
    | some (cap, s, st) =>
      match st.takers with
      -- `takers.nonEmpty` (`P:79-81`)
      | t :: rest =>
        modRet s { st with heap := BH.insert le st.heap a, size := st.size + 1, takers := rest } (dCompleteVoid t .unit)
      | [] =>
        -- `size < capacity` (`P:83-84`)
        if st.size < cap then modRet s { st with heap := BH.insert le st.heap a, size := st.size + 1 } dUnit
        -- (`P:86-102`)
        else modRet s { st with offerers := st.offerers ++ [w] } (dOfferWait o a w m p)
    | none => illTyped
  -- `tryOffer(a)` (`P:107-117`)
  | .tryOfferBody o a => prog (modFlatten (.tryOfferMod o a))
  | .tryOfferMod o a =>
    match stateOf v o with
    | some (cap, s, st) =>
      match st.takers with
      | t :: rest =>
        modRet s { st with heap := BH.insert le st.heap a, size := st.size + 1, takers := rest }
          (dCompleteAs t .unit (.bool true))
      | [] =>
        if st.size < cap then
          modRet s { st with heap := BH.insert le st.heap a, size := st.size + 1 } (dPure (.bool true))
        else modRet s st (dPure (.bool false))
    | none => illTyped
  -- `take` (`P:119-156`)
  | .takeBody o =>
    match arg with
    | .poll m p => prog (.flatMap (.delay PL.newDeferred.fn) (PL.takeK o m p).fn)
    | _ => illTyped
  | .takeK o m p =>
    match arg with
    | .deferred t => prog (modFlatten (.takeMod o t m p))
    | _ => illTyped
  | .takeMod o t m p =>
    match stateOf v o with
    | some (_, s, st) =>
      match st.heap with
      | _ :: _ =>
        -- `heap.take` = `BinomialHeap.take(trees)` then `head.get` (`BH:52-55`)
        match BH.takeT le st.heap with
        | some (rest, some a) =>
          match st.offerers with
          -- `heap.nonEmpty && offerers.isEmpty` (`P:123-125`)
          | [] => modRet s { st with heap := rest, size := st.size - 1 } (dPure a)
          -- `heap.nonEmpty` (`P:127-130`)
          | r :: tail => modRet s { st with heap := rest, size := st.size - 1, offerers := tail } (dCompleteAs r .unit a)
        | _ => { out := .throw assertErr }
      | [] =>
        -- (`P:132-153`)
        match st.offerers with
        | [] => modRet s { st with takers := st.takers ++ [t] } (dAwait o t m p)
        | r :: rest => modRet s { st with takers := st.takers ++ [t], offerers := rest } (dReleaseAwait o r t m p)
    | none => illTyped
  -- `tryTake` (`P:158-171`)
  | .tryTakeBody o => prog (modFlatten (.tryTakeMod o))
  | .tryTakeMod o =>
    match stateOf v o with
    | some (_, s, st) =>
      match st.heap with
      | _ :: _ =>
        match BH.takeT le st.heap with
        | some (rest, some a) =>
          match st.offerers with
          | [] => modRet s { st with heap := rest, size := st.size - 1 } (dPure (.some a))
          | r :: tail =>
            modRet s { st with heap := rest, size := st.size - 1, offerers := tail } (dCompleteAs r .unit (.some a))
        | _ => { out := .throw assertErr }
      | [] => modRet s st (dPure .none)
    | none => illTyped
  | .getState o =>
    match objOf? o with
    | some (_, s, _) => ret (v.refs.getD s .unit)
    | none => illTyped
  | .sizeK =>
    match St.ofVal? arg with
    | some st => ret (.nat st.size)
    | none => illTyped
  -- `cleanup` of `take` (`P:133-142`)
  | .cleanupTake o t =>
    match stateOf v o with
    | some (_, s, st) =>
      match dropId t st.takers with
      | [] => modRet s { st with takers := [] } dUnit
      | t2 :: rest => modRet s { st with takers := rest } (dCompleteVoid t2 .unit)
    | none => illTyped
  -- `cleanup` of `offer` (`P:89-98`)
  | .cleanupOffer o w =>
    match stateOf v o with
    | some (_, s, st) =>
      match dropId w st.offerers with
      | [] => modRet s { st with offerers := [] } dUnit
      | w2 :: rest => modRet s { st with offerers := rest } (dCompleteVoid w2 .unit)
    | none => illTyped
  | .takeNK o i limit acc =>
    match arg, unlistV acc with
    | .some a, some acc => prog (takeNLoopIO o (i + 1) limit (a :: acc))
    | .none, some acc => prog (.pure (listV acc.reverse))
    | _, _ => illTyped
  | .sinkNK o t l =>
    match arg, unlistV t with
    | .bool true, some t => prog (tryOfferNIO o t)
    | .bool false, _ => prog (.pure l)
    | _, _ => illTyped
  | .neverK =>
    match arg with
    | .deferred d => prog (IO.deferredGetOf d (v.deferred d))
    | _ => illTyped
  | .again o op =>
    match POp.ofVal? op with
    | some op => prog (opBase o op)
    | none => illTyped
  | .fixedTakeNBody o n => prog (tryTakeNIO o n)

def call? (le : Val → Val → Bool) (id : Nat) (arg : Val) (v : View) : Option UserResult :=
  match PL.ofId? id with
  | some l => some (call le l arg v)
  | none =>
    match objOf? id with
    | some _ => some { out := .throw objCallErr }
    | none => none

/-- `Order[Int]` on number values (the order of the difftest and of the witnesses). Other values
are not numbers: `false` (never compared in those programs). -/
def natLe : Val → Val → Bool
  | .nat a, .nat b => a ≤ b
  | _, _ => false

def env (le : Val → Val → Bool) (u : UserEnv) : UserEnv where
  call id arg refs := ((call? le id arg { refs }).getD (u.callV id arg { refs }))
  callV id arg v := ((call? le id arg v).getD (u.callV id arg v))

end CatsEffectInLean.Std.PQueue
