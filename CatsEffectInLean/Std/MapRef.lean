import CatsEffectInLean.Model.Mutex

/-!
# `std.MapRef` (mirror; Phase 7, track M)

`MapRef[IO, K, Option[V]]` (`std/shared/src/main/scala/cats/effect/std/MapRef.scala`, `MR` below)
and the JVM companion (`std/jvm-native/src/main/scala/cats/effect/std/MapRefCompanionPlatform.scala`,
`MRP` below) at `v3.7.1`. `K/Ref.scala` = `kernel/shared/src/main/scala/cats/effect/kernel/Ref.scala`,
`SyncRef.scala` = `kernel/jvm-native/src/main/scala/cats/effect/kernel/SyncRef.scala`. Four
implementations, mirrored as twins (decision 68):

* `kind = 0`: `ConcurrentHashMapImpl` (`MR:161-270`): `ofConcurrentHashMap` (`MR:310-317`),
  `inConcurrentHashMap` (`MR:291-298`), `fromConcurrentHashMap` (`MR:277-279`) and `MapRef.apply` when
  the instance is a `Sync` (`MR:52-60`; always for `IO`).
* `kind = 1`: `ScalaConcurrentMapImpl` (`MR:327-436`): `fromScalaConcurrentMap` (`MR:323-325`),
  `ofScalaConcurrentTrieMap`, `inScalaConcurrentTrieMap` (`MRP:24-32`).
* `kind = 2`: one `Ref[F, Map[K, V]]` and `Ref.lens` (`MR:157-159`): `ofSingleImmutableMap`
  (`MR:138-140`), `inSingleImmutableMap` (`MR:147-149`), `fromSingleImmutableMapRef`.
* `kind = 3`: `shardCount` such `Ref`s (`MR:72-131`): `ofShardedImmutableMap`, `inShardedImmutableMap`,
  `fromNonEmptySeqRefs`; key `k` uses shard `Math.abs(k.## % shardCount)` (`MR:126-129`). The key
  type of the mirror is `Int` with values `≥ 0` (`Nat`), so `k.## = k` and the shard is `k % n`.

Kinds 2 and 3 run the same code per key: `LensRef(ref)(_.get(k), m => _.fold(m - k)(v => m + (k -> v)))`
(`K/Ref.scala:409-461`) over a `SyncRef` (`Concurrent[F].ref` = `IO.ref` = `IO(Ref.unsafe(a))`,
`IO.scala:2161`, `:1822`; `Ref.in[G, F, A]` = `Sync[G].delay(unsafe(a))`, `K/Ref.scala:320-321`).

Wrappers: `defaultedRef`/`defaultedMapRef`/`withDefaultValue` (`LiftedRefDefaultStorage`, `MR:449-520`,
`:550-551`) with universal equality (`Eq.fromUniversalEquals`), and the `MapRefOptionOps` syntax
(`MR:522-549`). The `Ref` defaults that the implementations do not override (`getAndUpdate`,
`updateAndGet`, `getAndSet` of `LiftedRefDefaultStorage`; `K/Ref.scala:51-65`) are mirrored as the
defaults.

## The operations of `F = IO`

* `sync.delay(a)` / `F.delay` = `IO.delay` = `Delay` (`IO.scala:2104`, `:1284`); `sync.pure` =
  `Pure`; `sync.unit` = `Pure(())`; `F.map`/`.map` = `IO#map` = `Map`; `flatMap` = `FlatMap`
  (`IO.scala:2098-2102`). `fnone0.widen` is `IO#widen` = `this` (cats `Functor#widen` = a cast).
* `delay[F[Option[B]]] { ... }.flatten` (`MR:230-252`, `:393-414`) = cats `flatMap(ffa)(fa => fa)`
  (`FlatMap#flatten`, not overridden by `IO`'s instance): the thunk returns an effect code and
  `flattenK` builds the `IO` from it.
* One `Delay` thunk is one atomic step of the model: the `ConcurrentHashMap`/`TrieMap` operations in
  one thunk see no other fiber, and the `SyncRef` CAS loops (`SyncRef.scala:65-95`) succeed the first
  time. The `TrieMap` `tryModify` writes in a second `Delay` (`MR:402`), so another fiber can run
  between its read and its `putIfAbsent`.
* `List.fill(n)(()).traverse(_ => F.ref(Map.empty))` (`MR:76-78`, `:95-97`): cats-core 2.13.0
  `List.traverse` with a `StackSafeMonad` = `map(traverseDirectly(fa)(f))(_.toList)`,
  `traverseDirectly` = `foldLeft(pure(Chain.empty)) { (acc, a) => map2(acc, f(a))(_ :+ _) }`
  (`cats/instances/list.scala:121-125`, `cats/Traverse.scala:289-297`; `map2` = `flatMap(fa)(a =>
  map(fb)(b => f(a, b)))`, as in `Model/ParTraverse.lean`).

## Encoding

Closures `ML` (namespace 130; track M: 130..139).

* `Option[V]` is `Val.none` / `Val.some v`. A key is a `Nat`.
* A `ConcurrentHashMap` or `TrieMap` is a `Ref` cell of the model holding its entries:
  `listV [pair (nat k) v, ...]`. Its methods compare values with `equals` (`remove(k, v)`,
  `replace(k, old, new)`): `Val` equality.
* An immutable `Map` object is `pair (nat id) (listV entries)`. `id` stands for the object identity
  that `SyncRef`'s CAS compares (`ar.compareAndSet` is a reference comparison): `0` is the
  `Map.empty` singleton (`EmptyMap`); an initial non-empty map has `id = 1`; a map that `+` or `-`
  makes gets a fresh id (`allocRef` of a unit cell; `id` = the new cell's index `+ 1`, so it is
  larger than every id before it). Scala 2.13.16 (the `scala-library` of the difftest runner):
  `EmptyMap.updated` and `Map1..Map4.updated` always build a new object; `removed` of an absent key
  returns `this`; removing the last key returns `Map.empty` (`scala/collection/immutable/Map.scala:
  239-276`, `:351-358`, `:455-464`, `:576-587`). A fifth key makes a `HashMap`, whose `updated`
  returns `this` when the key holds the same value reference (`eq`): the mirror is exact for at most
  four keys in one `Map` (one shard). The difftest uses keys `0..3`.
* The `MapRef` object is `objV kind cells v`: a reference to `ML.obj kind cells v` (`cells` the
  `listV` of the table cell or of the shard cells, in order; `v` the variant). A per-key `Ref` is
  an `R` value (`conc`, `lens`, `dflt`); the public operations are `ML.op`/`ML.opD` (decision 58).
* User functions (`f` of `update`, `modify`, ...) are closure ids: they can raise and run twice
  (`modify` of `TrieMap` retries). `State` arguments of `modifyState`/`tryModifyState` are their run
  function `s => (s', b)` (`state.run(s).value` calls it once).

## Variants (not Cats Effect code; decision 63 battery)

`v = 0` is Cats Effect v3.7.1. Operation `i` (`opIdx`) with `v = vcode i w`: raises (`w = 0`,
`wrongErr`), never returns (`w = 1`), drops its effect (`w = 2`: `IO.pure(())`, no read, no write), or
doubles it (`w = 3`: runs twice). Factories (`i ≥ 17`): raise or never return. `v = 150`: `modify` and
`update` (and the operations built on them) of every kind read in one step and write in a later
one (a lost update under contention). `v = 151`: an `access` setter always writes and returns
`true` (it ignores the snapshot).
`v = oneSided + w` (`oneSided = 200`) applies `w` to kinds `≠ 0` only (wrong functions of the twin
statements).
-/

namespace CatsEffectInLean.Std.MapRef

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec

/-- The namespace of these closures (track M: 130..139). -/
def ns : Nat := 130

/-- `IllegalArgumentException("Shards count should be greater than zero")` (`MR:62-63`). -/
def iaeErr : Err := { code := 13000001 }

/-- The error of a wrong variant that raises (not Cats Effect code). -/
def wrongErr : Err := { code := 13000002 }

/-- An ill-typed call (a value of the wrong shape; never in a well-typed Scala program). -/
def illErr : Err := { code := Semaphore.illCode, kind := .fatal }

/-! ## Operation indices -/

def opGet : Nat := 0
def opSet : Nat := 1
def opGetAndSet : Nat := 2
def opUpdate : Nat := 3
def opModify : Nat := 4
def opTryUpdate : Nat := 5
def opTryModify : Nat := 6
def opAccess : Nat := 7
def opGetAndUpdate : Nat := 8
def opUpdateAndGet : Nat := 9
def opModifyState : Nat := 10
def opTryModifyState : Nat := 11
def opUnsetKey : Nat := 12
def opSetKeyValue : Nat := 13
def opGetAndSetKeyValue : Nat := 14
def opUpdateKeyValueIfSet : Nat := 15
def opModifyKeyValueIfSet : Nat := 16
/-- Factories: `ofConcurrentHashMap` 17, `inConcurrentHashMap` 18, `MapRef.apply` 19,
`ofScalaConcurrentTrieMap` 20, `inScalaConcurrentTrieMap` 21, `ofSingleImmutableMap` 22,
`inSingleImmutableMap` 23, `ofShardedImmutableMap` 24, `inShardedImmutableMap` 25. -/
def opFactory (f : Nat) : Nat := 17 + f

/-- The variant code of operation `i`, wrong kind `w` (0 raises, 1 hangs, 2 drops, 3 doubles). -/
def vcode (i w : Nat) : Nat := 4 * i + w + 1

/-- The base of the one-sided variants: `oneSided + v` applies `v` to the kinds `≠ 0` only. -/
def oneSided : Nat := 200

/-! ## Values: options, tables, immutable maps -/

/-- `Option[V]` as a value. -/
def optV : Option Val → Val
  | none => .none
  | some v => .some v

/-- The entries of a table or map. -/
def entries (x : Val) : List Val := (unlistV x).getD []

/-- `get(k)` on entries. -/
def entGet : List Val → Nat → Option Val
  | [], _ => none
  | .pair (.nat k') v :: rest, k => if k' == k then some v else entGet rest k
  | _ :: rest, k => entGet rest k

/-- Put `k -> v`: replace the entry of `k` in place, or append it. -/
def entPut : List Val → Nat → Val → List Val
  | [], k, v => [.pair (.nat k) v]
  | e@(.pair (.nat k') _) :: rest, k, v => if k' == k then .pair (.nat k) v :: rest else e :: entPut rest k v
  | e :: rest, k, v => e :: entPut rest k v

/-- Remove the entry of `k`. -/
def entDel : List Val → Nat → List Val
  | [], _ => []
  | e@(.pair (.nat k') _) :: rest, k => if k' == k then rest else e :: entDel rest k
  | e :: rest, k => e :: entDel rest k

/-- An immutable `Map` object: identity `id`, entries `es`. -/
def mapObj (id : Nat) (es : List Val) : Val := .pair (.nat id) (listV es)

/-- `Map.empty` (the `EmptyMap` singleton, `Map.scala:208`, `:239`). -/
def emptyMap : Val := mapObj 0 []

/-- The initial map of `ofSingleImmutableMap(map)`: `Map.empty` or a fresh object (`id = 1`). -/
def initMap (es : List Val) : Val := if es.isEmpty then emptyMap else mapObj 1 es

/-- The identity and the entries of a map object. -/
def mapOf? : Val → Option (Nat × List Val)
  | .pair (.nat id) es => (unlistV es).map (id, ·)
  | _ => none

/-- How many `allocRef` effects a list has. -/
def allocs (es : List UserEffect) : Nat := (es.filter fun | .allocRef _ => true | _ => false).length

/-- The fresh map id of a closure call in view `w` after the effects `pre`. -/
def freshId (w : View) (pre : List UserEffect) : Nat := w.refs.length + allocs pre + 1

/-- `fold(m - k)(v => m + (k -> v))` (`MR:159`): the map object after setting key `k` to `b` (an
`Option`), and the effects that make it (`allocRef` of the identity cell when a new object is
built). `none` if `m` or `b` has the wrong shape. -/
def lensSet (m : Val) (k : Nat) (b : Val) (w : View) (pre : List UserEffect) :
    Option (Val × List UserEffect) :=
  match mapOf? m, b with
  -- `m - k`: `this` if `k` is absent, `Map.empty` if it was the only key, else a new object
  | some (_, es), .none =>
    match entGet es k with
    | none => some (m, [])
    | some _ =>
      let es' := entDel es k
      if es'.isEmpty then some (emptyMap, [])
      else some (mapObj (freshId w pre) es', [.allocRef .unit])
  -- `m + (k -> v)`: always a new object
  | some (_, es), .some v => some (mapObj (freshId w pre) (entPut es k v), [.allocRef .unit])
  | _, _ => none

/-- `_.get(k)` (`MR:159`). -/
def lensGet (m : Val) (k : Nat) : Option Val :=
  match mapOf? m with
  | some (_, es) => some (optV (entGet es k))
  | none => none

/-! ## Per-key references -/

/-- A `Ref[IO, Option[V]]` (or `Ref[IO, V]` for `dflt`) of the mirror. -/
inductive R where
  /-- `new HandleRef(k)` of `ConcurrentHashMapImpl` (`c = 0`) or `ScalaConcurrentMapImpl` (`c = 1`)
  on the table cell `t` (`MR:170`, `:334`). -/
  | conc (c t k : Nat)
  /-- `Ref.lens(ref)(_.get(k), m => _.fold(m - k)(v => m + (k -> v)))` over the `SyncRef` cell `c`
  (`MR:159`). -/
  | lens (c k : Nat)
  /-- `defaultedRef(r, d)` = `new LiftedRefDefaultStorage(r, d)` (`MR:457-458`). -/
  | dflt (r : R) (d : Val)
  deriving DecidableEq, Repr

def R.toVal : R → Val
  | .conc c t k => .pair (.nat 0) (listV [.nat c, .ref t, .nat k])
  | .lens c k => .pair (.nat 1) (listV [.ref c, .nat k])
  | .dflt r d => .pair (.nat 2) (.pair r.toVal d)

def R.ofVal : Val → Option R
  | .pair (.nat 0) (.pair (.nat c) (.pair (.ref t) (.pair (.nat k) .unit))) => some (.conc c t k)
  | .pair (.nat 1) (.pair (.ref c) (.pair (.nat k) .unit)) => some (.lens c k)
  | .pair (.nat 2) (.pair r d) => (R.ofVal r).map (.dflt · d)
  | _ => none

/-! ## Closures -/

/-- The closures. `f`/`g` are function ids; `r` is an `R` value. -/
inductive ML where
  /-- The `MapRef` object (`cells`: `listV` of `.ref`). A value. -/
  | obj (kind : Nat) (cells : Val) (v : Nat)
  /-- The thunk of `new ConcurrentHashMap(...)` / `TrieMap.empty` (`MR:297`, `:316`; `MRP:26`, `:31`). -/
  | newTable
  /-- `map => new <Impl>(map)` / `lst => fromNonEmptySeqRefs(lst)` / `ref => fromSingleImmutableMapRef(ref)`:
  the object of kind `kind` (`arg`: `.ref c`, or the list of shard cells for kind 3). -/
  | mkObj (kind v : Nat)
  /-- The thunk of `Ref.unsafe(map)` (`SyncRef`). -/
  | newRef (m : Val)
  /-- `a => map(fb)(b => (a :+ b))` of `map2` in `traverseDirectly` (`fb = F.ref(Map.empty)`). -/
  | map2A
  /-- `b => a :+ b`. -/
  | snocK (a : Val)
  /-- `_.toList` (`Chain` to `List`; both are lists of the mirror). -/
  | toListK
  /-- `ConcurrentHashMap`/`TrieMap`: the thunk of `get` (`MR:198-201`, `:362-363`). -/
  | cGet (t k : Nat)
  /-- The thunk of `set(o)` (`MR:222-226`, `:384-388`). -/
  | cSet (t k : Nat) (o : Val)
  /-- The thunk of `getAndSet(o)` (`MR:203-209`, `:365-371`). -/
  | cGas (t k : Nat) (o : Val)
  /-- The thunk of `access` (`MR:172-196`, `:335-360`); `c` the implementation. -/
  | cAcc (c t k vv : Nat)
  /-- The setter of `access` (`init` the snapshot, an `Option`). -/
  | cSetter (c t k : Nat) (init : Val) (vv : Nat)
  /-- The thunk of the setter: `containsKey`, `putIfAbsent`, `remove(k, init)`, `replace(k, init, newV)`. -/
  | cCas (t k : Nat) (init o : Val) (vv : Nat)
  /-- The thunk of `tryModify(f)` (`MR:230-252`, `:393-414`): it returns an effect code. -/
  | cTry (c t k f : Nat)
  /-- `TrieMap`: the thunk of `map.putIfAbsent(k, newV).fold(b.some)(_ => None)` (`MR:402`). -/
  | trieIns (t k : Nat) (n b : Val)
  /-- `fa => fa` of `flatten` on an effect code. -/
  | flattenK
  /-- `{ case None => loop; case Some(b) => sync.pure(b) }` of `modify` (`MR:211-217`, `:373-379`). -/
  | modLoop (c t k f vv : Nat)
  /-- `{ case true => sync.unit; case false => loop }` of `update` (`MR:260-266`, `:422-428`). -/
  | updLoop (c t k f vv : Nat)
  /-- `opt => (f(opt), ())` of `tryUpdate` (`MR:257-258`, `:419-420`; `K/Ref.scala:434-435`; `MR:493-494`). -/
  | updPair (f : Nat)
  /-- `_.isDefined`. -/
  | isDefined
  /-- `a => (f(a), a)` (`getAndUpdate`, `K/Ref.scala:51`). -/
  | gau (f : Nat)
  /-- `a => { val newA = f(a); (newA, newA) }` (`updateAndGet`, `K/Ref.scala:61-65`). -/
  | uag (f : Nat)
  /-- `_ => a`. -/
  | constK (a : Val)
  /-- `state.run(_).value` / `a => f(a).value` (`MR:219-220`, `K/Ref.scala:449-452`): the run function `f`. -/
  | stRun (f : Nat)
  /-- `SyncRef`: the thunk of `get` (`SyncRef.scala:30`). -/
  | srGet (c : Nat)
  /-- The thunk of `update(g)` (`SyncRef.scala:65-73`); (variant `150`: `srUpdIO`). -/
  | srUpd (c g vv : Nat)
  /-- The thunk of `modify(g)` (`SyncRef.scala:86-95`); (variant `150`: `srModIO`). -/
  | srMod (c g vv : Nat)
  /-- The thunk of `tryModify(g)` (`SyncRef.scala:57-63`). -/
  | srTry (c g : Nat)
  /-- The thunk of `access` (`SyncRef.scala:47-52`). -/
  | srAcc (c vv : Nat)
  /-- `(a: A) => F.delay(ar.compareAndSet(snapshot, a))`. -/
  | srSetter (c : Nat) (snap : Val) (vv : Nat)
  /-- The thunk of `ar.compareAndSet(snapshot, a)` (a reference comparison: map identity). -/
  | srCas (c : Nat) (snap a : Val) (vv : Nat)
  /-- Variant 150: `a => { val p = g(a); delay(write p._1).as(p._2) }` after the read (`mode 0`;
  `mode 1`: `g` returns the new value, the answer is `()`): the write in a later step. -/
  | srWrite (c g mode : Nat)
  /-- Variant 150: `opt => { val (n, b) = f(opt); delay(set(n)).as(b) }` (`mode 0`; `mode 1`: `f`
  returns the new value and the answer is `()`). -/
  | cSplit (t k f mode : Nat)
  /-- `a => lensGet(a)` (`K/Ref.scala:417`). -/
  | lensGetK (k : Nat)
  /-- `a => lensModify(a)(f)` (`K/Ref.scala:419`, `:424-425`, `:460`). -/
  | lensMod (k f : Nat)
  /-- `a => (lensModify(a)(_ => b), lensGet(a))` (`getAndSet`, `K/Ref.scala:421-422`). -/
  | lensGas (k : Nat) (b : Val)
  /-- `a => { val oldB = lensGet(a); val (b, c) = f(oldB); (lensSet(a)(b), c) }` (`modify`,
  `tryModify`: `K/Ref.scala:427-432`, `:437-442`). -/
  | lensModify (k f : Nat)
  /-- `{ case (a, update) => (lensGet(a), b => update(lensSet(a)(b))) }` (`K/Ref.scala:454-458`). -/
  | lensAccMap (k : Nat)
  /-- `b => update(lensSet(a)(b))`. -/
  | lensSetter (k : Nat) (a : Val) (upd : Nat)
  /-- `_.getOrElse(default)` (`MR:476`). -/
  | dGet (d : Val)
  /-- `opt => { val s = opt.getOrElse(default); val (after, out) = f(s); if (after =!= default)
  (after.some, out) else (None, out) }` (`MR:496-502`, `:507-513`). -/
  | dMod (d : Val) (f : Nat)
  /-- `{ case (opt, cb) => (opt.getOrElse(default), s => if (s =!= default) cb(s.some) else cb(None)) }`
  (`MR:483-491`). -/
  | dAccMap (d : Val)
  /-- `s => if (s =!= default) cb(s.some) else cb(None)`. -/
  | dSetter (d : Val) (cb : Nat)
  /-- `{ case None => None; case Some(v) => f(v).some }` (`updateKeyValueIfSet`, `MR:536-540`). -/
  | ifSetUpd (f : Nat)
  /-- `{ case None => (None, None); case Some(v) => val (set, out) = f(v); (set.some, out.some) }`
  (`modifyKeyValueIfSet`, `MR:542-548`). -/
  | ifSetMod (f : Nat)
  /-- Variant only: `d => d.get` of a new `Deferred` (never returns). -/
  | neverK
  /-- Variant only: `_ => op` (the second run of a "doubles" variant). -/
  | again (i m k : Nat) (d arg : Val)
  /-- Public operations for user code (decision 58): `_ => mapRef(k).<op i>(arg)`. -/
  | op (i m k : Nat) (arg : Val)
  /-- `_ => mapRef.withDefaultValue(d)(k).<op i>(arg)` (`i ≤ 11`). -/
  | opD (i m k : Nat) (d arg : Val)
  /-- `_ => <factory f>` (`f` = 0..8 as in `opFactory`; `n` the shard count, `init` the entries). -/
  | opNew (f n : Nat) (init : Val)
  deriving DecidableEq, Repr

def ML.toVal : ML → Val
  | .obj kind cells v => cloVal ns 0 [.nat kind, cells, .nat v]
  | .newTable => cloVal ns 1 []
  | .mkObj kind v => cloVal ns 2 [.nat kind, .nat v]
  | .newRef m => cloVal ns 3 [m]
  | .map2A => cloVal ns 4 []
  | .snocK a => cloVal ns 5 [a]
  | .toListK => cloVal ns 6 []
  | .cGet t k => cloVal ns 7 [.ref t, .nat k]
  | .cSet t k o => cloVal ns 8 [.ref t, .nat k, o]
  | .cGas t k o => cloVal ns 9 [.ref t, .nat k, o]
  | .cAcc c t k vv => cloVal ns 10 [.nat c, .ref t, .nat k, .nat vv]
  | .cSetter c t k init vv => cloVal ns 11 [.nat c, .ref t, .nat k, init, .nat vv]
  | .cCas t k init o vv => cloVal ns 12 [.ref t, .nat k, init, o, .nat vv]
  | .cTry c t k f => cloVal ns 13 [.nat c, .ref t, .nat k, .fn f]
  | .trieIns t k n b => cloVal ns 14 [.ref t, .nat k, n, b]
  | .flattenK => cloVal ns 15 []
  | .modLoop c t k f vv => cloVal ns 16 [.nat c, .ref t, .nat k, .fn f, .nat vv]
  | .updLoop c t k f vv => cloVal ns 17 [.nat c, .ref t, .nat k, .fn f, .nat vv]
  | .updPair f => cloVal ns 18 [.fn f]
  | .isDefined => cloVal ns 19 []
  | .gau f => cloVal ns 20 [.fn f]
  | .uag f => cloVal ns 21 [.fn f]
  | .constK a => cloVal ns 22 [a]
  | .stRun f => cloVal ns 23 [.fn f]
  | .srGet c => cloVal ns 24 [.ref c]
  | .srUpd c g vv => cloVal ns 25 [.ref c, .fn g, .nat vv]
  | .srMod c g vv => cloVal ns 26 [.ref c, .fn g, .nat vv]
  | .srTry c g => cloVal ns 27 [.ref c, .fn g]
  | .srAcc c vv => cloVal ns 28 [.ref c, .nat vv]
  | .srSetter c snap vv => cloVal ns 29 [.ref c, snap, .nat vv]
  | .srCas c snap a vv => cloVal ns 30 [.ref c, snap, a, .nat vv]
  | .srWrite c g mode => cloVal ns 31 [.ref c, .fn g, .nat mode]
  | .cSplit t k f mode => cloVal ns 46 [.ref t, .nat k, .fn f, .nat mode]
  | .lensGetK k => cloVal ns 32 [.nat k]
  | .lensMod k f => cloVal ns 33 [.nat k, .fn f]
  | .lensGas k b => cloVal ns 34 [.nat k, b]
  | .lensModify k f => cloVal ns 35 [.nat k, .fn f]
  | .lensAccMap k => cloVal ns 36 [.nat k]
  | .lensSetter k a upd => cloVal ns 37 [.nat k, a, .fn upd]
  | .dGet d => cloVal ns 38 [d]
  | .dMod d f => cloVal ns 39 [d, .fn f]
  | .dAccMap d => cloVal ns 40 [d]
  | .dSetter d cb => cloVal ns 41 [d, .fn cb]
  | .ifSetUpd f => cloVal ns 42 [.fn f]
  | .ifSetMod f => cloVal ns 43 [.fn f]
  | .neverK => cloVal ns 44 []
  | .again i m k d arg => cloVal ns 45 [.nat i, .fn m, .nat k, d, arg]
  | .op i m k arg => cloVal ns 50 [.nat i, .fn m, .nat k, arg]
  | .opD i m k d arg => cloVal ns 51 [.nat i, .fn m, .nat k, d, arg]
  | .opNew f n init => cloVal ns 52 [.nat f, .nat n, init]

def ML.ofFields : Nat → List Val → Option ML
  | 0, [.nat kind, cells, .nat v] => some (.obj kind cells v)
  | 1, [] => some .newTable
  | 2, [.nat kind, .nat v] => some (.mkObj kind v)
  | 3, [m] => some (.newRef m)
  | 4, [] => some .map2A
  | 5, [a] => some (.snocK a)
  | 6, [] => some .toListK
  | 7, [.ref t, .nat k] => some (.cGet t k)
  | 8, [.ref t, .nat k, o] => some (.cSet t k o)
  | 9, [.ref t, .nat k, o] => some (.cGas t k o)
  | 10, [.nat c, .ref t, .nat k, .nat vv] => some (.cAcc c t k vv)
  | 11, [.nat c, .ref t, .nat k, init, .nat vv] => some (.cSetter c t k init vv)
  | 12, [.ref t, .nat k, init, o, .nat vv] => some (.cCas t k init o vv)
  | 13, [.nat c, .ref t, .nat k, .fn f] => some (.cTry c t k f)
  | 14, [.ref t, .nat k, n, b] => some (.trieIns t k n b)
  | 15, [] => some .flattenK
  | 16, [.nat c, .ref t, .nat k, .fn f, .nat vv] => some (.modLoop c t k f vv)
  | 17, [.nat c, .ref t, .nat k, .fn f, .nat vv] => some (.updLoop c t k f vv)
  | 18, [.fn f] => some (.updPair f)
  | 19, [] => some .isDefined
  | 20, [.fn f] => some (.gau f)
  | 21, [.fn f] => some (.uag f)
  | 22, [a] => some (.constK a)
  | 23, [.fn f] => some (.stRun f)
  | 24, [.ref c] => some (.srGet c)
  | 25, [.ref c, .fn g, .nat vv] => some (.srUpd c g vv)
  | 26, [.ref c, .fn g, .nat vv] => some (.srMod c g vv)
  | 27, [.ref c, .fn g] => some (.srTry c g)
  | 28, [.ref c, .nat vv] => some (.srAcc c vv)
  | 29, [.ref c, snap, .nat vv] => some (.srSetter c snap vv)
  | 30, [.ref c, snap, a, .nat vv] => some (.srCas c snap a vv)
  | 31, [.ref c, .fn g, .nat mode] => some (.srWrite c g mode)
  | 46, [.ref t, .nat k, .fn f, .nat mode] => some (.cSplit t k f mode)
  | 32, [.nat k] => some (.lensGetK k)
  | 33, [.nat k, .fn f] => some (.lensMod k f)
  | 34, [.nat k, b] => some (.lensGas k b)
  | 35, [.nat k, .fn f] => some (.lensModify k f)
  | 36, [.nat k] => some (.lensAccMap k)
  | 37, [.nat k, a, .fn upd] => some (.lensSetter k a upd)
  | 38, [d] => some (.dGet d)
  | 39, [d, .fn f] => some (.dMod d f)
  | 40, [d] => some (.dAccMap d)
  | 41, [d, .fn cb] => some (.dSetter d cb)
  | 42, [.fn f] => some (.ifSetUpd f)
  | 43, [.fn f] => some (.ifSetMod f)
  | 44, [] => some .neverK
  | 45, [.nat i, .fn m, .nat k, d, arg] => some (.again i m k d arg)
  | 50, [.nat i, .fn m, .nat k, arg] => some (.op i m k arg)
  | 51, [.nat i, .fn m, .nat k, d, arg] => some (.opD i m k d arg)
  | 52, [.nat f, .nat n, init] => some (.opNew f n init)
  | _, _ => none

def ML.id (l : ML) : Nat := 2 * valToNat l.toVal + 1
def ML.fn (l : ML) : Fn := .user l.id

def ML.ofId? (id : Nat) : Option ML :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == ns then ML.ofFields tag fs else none
    | none => none
  else none

/-- The `MapRef` object value. -/
def objV (kind : Nat) (cells : Val) (v : Nat) : Val := .fn (ML.obj kind cells v).id

/-- The fields `(kind, cells, v)` of a `MapRef` object id. -/
def objOf? (m : Nat) : Option (Nat × List Nat × Nat) :=
  match ML.ofId? m with
  | some (.obj kind cells v) =>
    let cs := (entries cells).filterMap fun | .ref c => some c | _ => none
    if cs.isEmpty then none else some (kind, cs, v)
  | _ => none

/-- `mapRef(k)` (`MR:269`, `:434`, `:159`, `:126-130`): the per-key `Ref` of object `(kind, cells)`. -/
def baseR (kind : Nat) (cells : List Nat) (k : Nat) : R :=
  if kind ≤ 1 then .conc kind (cells.headD 0) k
  -- `val location = Math.abs(k.## % shardCount)`: `k ≥ 0`, so `k % shardCount`
  else .lens (cells.getD (k % cells.length) 0) k

/-! ## Terms -/

/-- Variant only: a program that never returns (a new `Deferred`, then its `get`). -/
def neverIO : IO := .flatMap (.delay Mutex.ML.newDeferred.fn) ML.neverK.fn

/-- An effect code: `sync.pure(x)`. -/
def pureCode (x : Val) : Val := .pair (.nat 0) x

/-- An effect code: the `TrieMap` `sync.delay(map.putIfAbsent(k, newV)...)` (`MR:402`). -/
def insCode (t k : Nat) (n b : Val) : Val := .pair (.nat 1) (listV [.ref t, .nat k, n, b])

/-- `tryModify(f)` of `ConcurrentHashMapImpl`/`ScalaConcurrentMapImpl`: `delay { ... }.flatten`. -/
def concTryIO (c t k f : Nat) : IO := .flatMap (.delay (ML.cTry c t k f).fn) ML.flattenK.fn

/-- `modify(f)` = `loop` (`MR:211-217`, `:373-379`). Variant `150` (not Cats Effect code): read and
`f` in one step, the write in a later step (`ML.cSplit`). -/
def concModifyIO (c t k f vv : Nat) : IO :=
  if vv == 150 then .flatMap (.delay (ML.cGet t k).fn) (ML.cSplit t k f 0).fn
  else .flatMap (concTryIO c t k f) (ML.modLoop c t k f vv).fn

/-- `tryUpdate(f)` = `tryModify { opt => (f(opt), ()) }.map(_.isDefined)`. -/
def concTryUpdIO (c t k f : Nat) : IO := .map (concTryIO c t k (ML.updPair f).id) ML.isDefined.fn

/-- `update(f)` = `loop` (`MR:260-266`, `:422-428`); variant `150` as in `concModifyIO`. -/
def concUpdateIO (c t k f vv : Nat) : IO :=
  if vv == 150 then .flatMap (.delay (ML.cGet t k).fn) (ML.cSplit t k f 1).fn
  else .flatMap (concTryUpdIO c t k f) (ML.updLoop c t k f vv).fn

/-- The operations of `HandleRef` of kind `c` (`MR:170-267`, `:334-429`). -/
def concIO (i c t k : Nat) (arg : Val) (vv : Nat) : IO :=
  match i, arg with
  | 0, _ => .delay (ML.cGet t k).fn
  | 1, o => .delay (ML.cSet t k o).fn
  | 2, o => .delay (ML.cGas t k o).fn
  | 3, .fn f => concUpdateIO c t k f vv
  | 4, .fn f => concModifyIO c t k f vv
  | 5, .fn f => concTryUpdIO c t k f
  | 6, .fn f => concTryIO c t k f
  | 7, _ => .delay (ML.cAcc c t k vv).fn
  -- `getAndUpdate`, `updateAndGet`: the `Ref` defaults (`K/Ref.scala:51`, `:61-65`) call `modify`
  | 8, .fn f => concModifyIO c t k (ML.gau f).id vv
  | 9, .fn f => concModifyIO c t k (ML.uag f).id vv
  -- `modifyState(state)` = `modify(state.run(_).value)` (`MR:219-220`, `:381-382`)
  | 10, .fn f => concModifyIO c t k (ML.stRun f).id vv
  -- `tryModifyState(state)` = `tryModify(state.run(_).value)` (`MR:254-255`, `:416-417`)
  | 11, .fn f => concTryIO c t k (ML.stRun f).id
  | _, _ => .error illErr

/-- `underlying.modify(g)` of the `SyncRef` cell `c`. Variant `150` (not Cats Effect code): read in
one step, write in a later one. -/
def srModIO (c g vv : Nat) : IO :=
  if vv == 150 then .flatMap (.delay (ML.srGet c).fn) (ML.srWrite c g 0).fn
  else .delay (ML.srMod c g vv).fn

/-- `underlying.update(g)` of the `SyncRef` cell `c`; variant `150` as in `srModIO`. -/
def srUpdIO (c g vv : Nat) : IO :=
  if vv == 150 then .flatMap (.delay (ML.srGet c).fn) (ML.srWrite c g 1).fn
  else .delay (ML.srUpd c g vv).fn

/-- `LensRef.modify(f)` (`K/Ref.scala:427-432`). -/
def lensModifyIO (c k f vv : Nat) : IO := srModIO c (ML.lensModify k f).id vv

/-- `LensRef.tryModify(f)` (`K/Ref.scala:437-442`). -/
def lensTryIO (c k f : Nat) : IO := .delay (ML.srTry c (ML.lensModify k f).id).fn

/-- The operations of `LensRef` over the `SyncRef` cell `c` (`K/Ref.scala:409-461`). -/
def lensIO (i c k : Nat) (arg : Val) (vv : Nat) : IO :=
  match i, arg with
  | 0, _ => .map (.delay (ML.srGet c).fn) (ML.lensGetK k).fn
  -- `set(b)` = `underlying.update(a => lensModify(a)(_ => b))` (`K/Ref.scala:419`)
  | 1, b => srUpdIO c (ML.lensMod k (ML.constK b).id).id vv
  | 2, b => srModIO c (ML.lensGas k b).id vv
  | 3, .fn f => srUpdIO c (ML.lensMod k f).id vv
  | 4, .fn f => lensModifyIO c k f vv
  -- `tryUpdate(f)` = `F.map(tryModify(a => (f(a), ())))(_.isDefined)` (`K/Ref.scala:434-435`)
  | 5, .fn f => .map (lensTryIO c k (ML.updPair f).id) ML.isDefined.fn
  | 6, .fn f => lensTryIO c k f
  | 7, _ => .map (.delay (ML.srAcc c vv).fn) (ML.lensAccMap k).fn
  | 8, .fn f => lensModifyIO c k (ML.gau f).id vv
  | 9, .fn f => lensModifyIO c k (ML.uag f).id vv
  -- `val f = state.runF.value; modify(a => f(a).value)` (`K/Ref.scala:449-452`)
  | 10, .fn f => lensModifyIO c k (ML.stRun f).id vv
  | 11, .fn f => lensTryIO c k (ML.stRun f).id
  | _, _ => .error illErr

/-- The operations of a base `Ref` (`conc` or `lens`). -/
def baseIO (i : Nat) (r : R) (arg : Val) (vv : Nat) : IO :=
  match r with
  | .conc c t k => concIO i c t k arg vv
  | .lens c k => lensIO i c k arg vv
  | .dflt .. => .error illErr

/-- The operations of a `Ref` (`LiftedRefDefaultStorage`: `MR:472-520`). -/
def refIO (i : Nat) (r : R) (arg : Val) (vv : Nat) : IO :=
  match r with
  | .dflt r0 d =>
    match i, arg with
    -- `get` = `ref.get.map(_.getOrElse(default))`
    | 0, _ => .map (baseIO 0 r0 .unit vv) (ML.dGet d).fn
    -- `set(a)` = `if (a =!= default) ref.set(a.some) else ref.set(None)`
    | 1, a => baseIO 1 r0 (if a != d then .some a else .none) vv
    -- `getAndSet(a)` = `getAndUpdate(_ => a)` = `modify { s => (f(s), s) }` (`K/Ref.scala:51`, `:56`)
    | 2, a => baseIO 4 r0 (.fn (ML.dMod d (ML.gau (ML.constK a).id).id).id) vv
    -- `update(f)` = `modify((s: A) => (f(s), ()))`
    | 3, .fn f => baseIO 4 r0 (.fn (ML.dMod d (ML.updPair f).id).id) vv
    | 4, .fn f => baseIO 4 r0 (.fn (ML.dMod d f).id) vv
    -- `tryUpdate(f)` = `tryModify { (s: A) => (f(s), ()) }.map(_.isDefined)`
    | 5, .fn f => .map (baseIO 6 r0 (.fn (ML.dMod d (ML.updPair f).id).id) vv) ML.isDefined.fn
    | 6, .fn f => baseIO 6 r0 (.fn (ML.dMod d f).id) vv
    -- `access` = `ref.access.map { ... }`
    | 7, _ => .map (baseIO 7 r0 .unit vv) (ML.dAccMap d).fn
    | 8, .fn f => baseIO 4 r0 (.fn (ML.dMod d (ML.gau f).id).id) vv
    | 9, .fn f => baseIO 4 r0 (.fn (ML.dMod d (ML.uag f).id).id) vv
    -- `modifyState(state)` = `modify { s => state.run(s).value }`
    | 10, .fn f => baseIO 4 r0 (.fn (ML.dMod d (ML.stRun f).id).id) vv
    | 11, .fn f => baseIO 6 r0 (.fn (ML.dMod d (ML.stRun f).id).id) vv
    | _, _ => .error illErr
  | r => baseIO i r arg vv

/-- The `MapRefOptionOps` (`MR:527-549`) and the `Ref` operations: operation `i` on `r`. -/
def opBase (i : Nat) (r : R) (arg : Val) (vv : Nat) : IO :=
  match i, arg with
  -- `unsetKey(k)` = `mRef(k).set(None)`
  | 12, _ => refIO 1 r .none vv
  -- `setKeyValue(k, v)` = `mRef(k).set(v.some)`
  | 13, v => refIO 1 r (.some v) vv
  -- `getAndSetKeyValue(k, v)` = `mRef(k).getAndSet(v.some)`
  | 14, v => refIO 2 r (.some v) vv
  -- `updateKeyValueIfSet(k, f)` = `mRef(k).update { case None => None; case Some(v) => f(v).some }`
  | 15, .fn f => refIO 3 r (.fn (ML.ifSetUpd f).id) vv
  -- `modifyKeyValueIfSet(k, f)` = `mRef(k).modify { ... }`
  | 16, .fn f => refIO 4 r (.fn (ML.ifSetMod f).id) vv
  | i, a => if i ≤ 11 then refIO i r a vv else .error illErr

/-- The per-key `Ref` of object `m`, key `k`, default `d` (`.unit`: no default; `.some d`:
`withDefaultValue(d)`, `MR:550-551`). -/
def refOf? (m k : Nat) (d : Val) : Option (R × Nat × Nat) :=
  match objOf? m with
  | some (kind, cells, v) =>
    let r0 := baseR kind cells k
    match d with
    | .some dv => some (.dflt r0 dv, kind, v)
    | _ => some (r0, kind, v)
  | none => none

/-- Operation `i` of object `m` on key `k` (default `d`) with argument `arg` (its variant applies;
`v = 0`: Cats Effect). -/
def opIO (i m k : Nat) (d arg : Val) : IO :=
  match refOf? m k d with
  | some (r, kind, v0) =>
    let v := if oneSided ≤ v0 then (if kind != 0 then v0 - oneSided else 0) else v0
    if v == vcode i 0 then .error wrongErr
    else if v == vcode i 1 then neverIO
    else if v == vcode i 2 then .pure .unit
    else if v == vcode i 3 then .flatMap (opBase i r arg v) (ML.again i m k d arg).fn
    else opBase i r arg v
  | none => .error illErr

/-- Factory `f` (`opFactory`): `n` the shard count (kinds 24, 25), `init` the entries of the initial
map (22, 23). `v` is the variant of the object. -/
def factoryIO (f n : Nat) (init : List Val) (v : Nat := 0) : IO :=
  let i := opFactory f
  if v == vcode i 0 then .error wrongErr
  else if v == vcode i 1 then neverIO
  else
    match f with
    -- `Sync[F].delay(new ConcurrentHashMap[K, V](...)).map(fromConcurrentHashMap[F, K, V])`
    -- (`MR:310-317`, `:291-298`); `MapRef.apply` with a `Sync` (`MR:52-55`)
    | 0 | 1 | 2 => .map (.delay ML.newTable.fn) (ML.mkObj 0 v).fn
    -- `Sync[F].delay(TrieMap.empty[K, V]).map(MapRef.fromScalaConcurrentMap[F, K, V](_))` (`MRP:24-32`)
    | 3 | 4 => .map (.delay ML.newTable.fn) (ML.mkObj 1 v).fn
    -- `Concurrent[F].ref(map).map(fromSingleImmutableMapRef[F, K, V](_))` (`MR:138-140`);
    -- `Ref.in[G, F, Map[K, V]](map).map(...)` (`MR:147-149`)
    | 5 | 6 => .map (.delay (ML.newRef (initMap init)).fn) (ML.mkObj 2 v).fn
    -- `if (shardCount >= 1) List.fill(shardCount)(()).traverse(_ => ...).map(lst =>
    -- fromNonEmptySeqRefs(...)) else raiseError(noShardsException)` (`MR:72-101`)
    | 7 | 8 =>
      if n ≥ 1 then .map (.map (shardTraverse n) ML.toListK.fn) (ML.mkObj 3 v).fn
      else .error iaeErr
    | _ => .error illErr
where
  /-- `foldLeft(pure(Chain.empty)) { (acc, a) => map2(acc, f(a))(_ :+ _) }`. -/
  shardTraverse : Nat → IO
  | 0 => .pure (listV [])
  | n + 1 => .flatMap (shardTraverse n) ML.map2A.fn

/-! ## The closures -/

private def ret (x : Val) : UserResult := { out := .ret x }
private def prog (p : IO) : UserResult := { out := .prog p }
private def illTyped : UserResult := { out := .throw illErr }

/-- The result `r` of a pure user function, mapped by `g` (a throw stays; a program is ill-typed).
`g` may add effects after those of `r`. -/
def thenPure (r : UserResult) (g : Val → List UserEffect → UserResult) : UserResult :=
  match r.out with
  | .ret x => let r' := g x r.effects; { effects := r.effects ++ r'.effects, out := r'.out }
  | .throw _ => r
  | .prog _ => { r with out := .throw illErr }

/-- The `Option` of a value (`.none`/`.some`); `none` for another shape. -/
def optOf? : Val → Option (Option Val)
  | .none => some none
  | .some v => some (some v)
  | _ => none

/-- The table of cell `t` in view `w`. -/
def tbl (w : View) (t : Nat) : List Val := entries (w.refs.getD t .unit)

/-- Run closure `l`. `uc` runs a function id (a user closure, or a closure of this mirror). -/
def call (uc : Nat → Val → View → UserResult) (l : ML) (arg : Val) (w : View) : UserResult :=
  match l with
  | .obj .. => illTyped
  | .newTable => { effects := [.allocRef (listV [])], out := .ret (.ref w.refs.length) }
  | .mkObj kind v =>
    match kind, arg with
    | 3, cs => ret (objV 3 cs v)
    | _, .ref c => ret (objV kind (listV [.ref c]) v)
    | _, _ => illTyped
  | .newRef m => { effects := [.allocRef m], out := .ret (.ref w.refs.length) }
  -- `a => map(fb)(b => a :+ b)` with `fb = F.ref(Map.empty)` = `Delay(Ref.unsafe(Map.empty))`
  | .map2A => prog (.map (.delay (ML.newRef emptyMap).fn) (ML.snocK arg).fn)
  | .snocK a => ret (listV (entries a ++ [arg]))
  | .toListK => ret arg
  -- `Option(chm.get(k))` / `map.get(k)`
  | .cGet t k => ret (optV (entGet (tbl w t) k))
  -- `case None => chm.remove(k); case Some(v) => chm.put(k, v)`
  | .cSet t k o =>
    match optOf? o with
    | some none => { effects := [.writeRef t (listV (entDel (tbl w t) k))], out := .ret .unit }
    | some (some v) => { effects := [.writeRef t (listV (entPut (tbl w t) k v))], out := .ret .unit }
    | none => illTyped
  -- `Option(chm.remove(k))` / `Option(chm.put(k, v))`: the previous value
  | .cGas t k o =>
    let old := optV (entGet (tbl w t) k)
    match optOf? o with
    | some none => { effects := [.writeRef t (listV (entDel (tbl w t) k))], out := .ret old }
    | some (some v) => { effects := [.writeRef t (listV (entPut (tbl w t) k v))], out := .ret old }
    | none => illTyped
  -- `val init = chm.get(k); ... (init, set)`
  | .cAcc c t k vv =>
    let init := optV (entGet (tbl w t) k)
    ret (.pair init (.fn (ML.cSetter c t k init vv).id))
  | .cSetter _ t k init vv => prog (.delay (ML.cCas t k init arg vv).fn)
  | .cCas t k init o vv =>
    let es := tbl w t
    let cur := entGet es k
    let put (v : Val) : UserResult := { effects := [.writeRef t (listV (entPut es k v))], out := .ret (.bool true) }
    let del : UserResult := { effects := [.writeRef t (listV (entDel es k))], out := .ret (.bool true) }
    if vv == 151 then
      match optOf? o with
      | some none => del
      | some (some v) => put v
      | none => illTyped
    else
    match optOf? init, optOf? o with
    -- init null: `!chm.containsKey(k)` / `chm.putIfAbsent(k, newV) == null`
    | some none, some none => ret (.bool cur.isNone)
    | some none, some (some v) => if cur.isNone then put v else ret (.bool false)
    -- init present: `chm.remove(k, init)` / `chm.replace(k, init, newV)` (`equals`)
    | some (some i), some none => if cur == some i then del else ret (.bool false)
    | some (some i), some (some v) => if cur == some i then put v else ret (.bool false)
    | _, _ => illTyped
  -- `tryModify`: one step that reads, calls `f`, and writes (`ConcurrentHashMapImpl`) or returns
  -- the code of the `TrieMap` insert
  | .cTry c t k f =>
    let es := tbl w t
    let init := entGet es k
    thenPure (uc f (optV init) w) fun p _ =>
      match p with
      | .pair n b =>
        match init, optOf? n with
        -- `case (None, b) => sync.pure(b.some)` (no-op)
        | none, some none => ret (pureCode (.some b))
        -- `case (Some(newV), b) => if (chm.putIfAbsent(k, newV) == null) ...` / `sync.delay(map.putIfAbsent ...)`
        | none, some (some nv) =>
          if c == 0 then { effects := [.writeRef t (listV (entPut es k nv))], out := .ret (pureCode (.some b)) }
          else ret (insCode t k nv b)
        -- `chm.remove(k, init)` / `map.remove(k, initV)`: succeeds (same step)
        | some _, some none => { effects := [.writeRef t (listV (entDel es k))], out := .ret (pureCode (.some b)) }
        -- `chm.replace(k, init, next)` / `map.replace(k, initV, next)`
        | some _, some (some nv) => { effects := [.writeRef t (listV (entPut es k nv))], out := .ret (pureCode (.some b)) }
        | _, none => illTyped
      | _ => illTyped
  | .trieIns t k n b =>
    let es := tbl w t
    match entGet es k with
    | none => { effects := [.writeRef t (listV (entPut es k n))], out := .ret (.some b) }
    | some _ => ret .none
  | .flattenK =>
    match arg with
    | .pair (.nat 0) x => prog (.pure x)
    | .pair (.nat 1) (.pair (.ref t) (.pair (.nat k) (.pair n (.pair b .unit)))) =>
      prog (.delay (ML.trieIns t k n b).fn)
    | _ => illTyped
  | .modLoop c t k f vv =>
    match arg with
    | .none => prog (concModifyIO c t k f vv)
    | .some b => prog (.pure b)
    | _ => illTyped
  | .updLoop c t k f vv =>
    match arg with
    | .bool true => prog (.pure .unit)
    | .bool false => prog (concUpdateIO c t k f vv)
    | _ => illTyped
  | .updPair f => thenPure (uc f arg w) fun x _ => ret (.pair x .unit)
  | .isDefined =>
    match arg with
    | .none => ret (.bool false)
    | .some _ => ret (.bool true)
    | _ => illTyped
  | .gau f => thenPure (uc f arg w) fun x _ => ret (.pair x arg)
  | .uag f => thenPure (uc f arg w) fun x _ => ret (.pair x x)
  | .constK a => ret a
  | .stRun f => uc f arg w
  | .srGet c => ret (w.refs.getD c .unit)
  | .srUpd c g _ =>
    let a := w.refs.getD c .unit
    thenPure (uc g a w) fun u _ => { effects := [.writeRef c u], out := .ret .unit }
  | .srMod c g _ =>
    let a := w.refs.getD c .unit
    thenPure (uc g a w) fun p _ =>
      match p with
      | .pair u b => { effects := [.writeRef c u], out := .ret b }
      | _ => illTyped
  | .srTry c g =>
    let a := w.refs.getD c .unit
    thenPure (uc g a w) fun p _ =>
      match p with
      | .pair u b => { effects := [.writeRef c u], out := .ret (.some b) }
      | _ => illTyped
  | .srAcc c vv =>
    let snap := w.refs.getD c .unit
    ret (.pair snap (.fn (ML.srSetter c snap vv).id))
  | .srSetter c snap vv => prog (.delay (ML.srCas c snap arg vv).fn)
  | .srCas c snap a vv =>
    if vv == 151 || w.refs.getD c .unit == snap then { effects := [.writeRef c a], out := .ret (.bool true) }
    else ret (.bool false)
  | .srWrite c g mode =>
    thenPure (uc g arg w) fun p _ =>
      match mode, p with
      | 0, .pair u b => prog (.map (.delay (ML.srCas c .unit u 151).fn) (ML.constK b).fn)
      | 1, u => prog (.map (.delay (ML.srCas c .unit u 151).fn) (ML.constK .unit).fn)
      | _, _ => illTyped
  | .cSplit t k f mode =>
    thenPure (uc f arg w) fun p _ =>
      match mode, p with
      | 0, .pair n b => prog (.map (.delay (ML.cSet t k n).fn) (ML.constK b).fn)
      | 1, n => prog (.delay (ML.cSet t k n).fn)
      | _, _ => illTyped
  | .lensGetK k =>
    match lensGet arg k with
    | some o => ret o
    | none => illTyped
  -- `lensModify(a)(f)` = `lensSet(a)(f(lensGet(a)))`
  | .lensMod k f =>
    match lensGet arg k with
    | some o =>
      thenPure (uc f o w) fun b pre =>
        match lensSet arg k b w pre with
        | some (m', es) => { effects := es, out := .ret m' }
        | none => illTyped
    | none => illTyped
  | .lensGas k b =>
    match lensGet arg k with
    | some o =>
      match lensSet arg k b w [] with
      | some (m', es) => { effects := es, out := .ret (.pair m' o) }
      | none => illTyped
    | none => illTyped
  | .lensModify k f =>
    match lensGet arg k with
    | some o =>
      thenPure (uc f o w) fun p pre =>
        match p with
        | .pair b c =>
          match lensSet arg k b w pre with
          | some (m', es) => { effects := es, out := .ret (.pair m' c) }
          | none => illTyped
        | _ => illTyped
    | none => illTyped
  | .lensAccMap k =>
    match arg with
    | .pair a (.fn upd) =>
      match lensGet a k with
      | some o => ret (.pair o (.fn (ML.lensSetter k a upd).id))
      | none => illTyped
    | _ => illTyped
  -- `b => update(lensSet(a)(b))`: the new map is built when the setter is called
  | .lensSetter k a upd =>
    match lensSet a k arg w [] with
    | some (m', es) => let r := uc upd m' w; { r with effects := es ++ r.effects }
    | none => illTyped
  | .dGet d =>
    match optOf? arg with
    | some o => ret (o.getD d)
    | none => illTyped
  | .dMod d f =>
    match optOf? arg with
    | some o =>
      thenPure (uc f (o.getD d) w) fun p _ =>
        match p with
        | .pair after out => ret (.pair (if after != d then .some after else .none) out)
        | _ => illTyped
    | none => illTyped
  | .dAccMap d =>
    match arg with
    | .pair o (.fn cb) =>
      match optOf? o with
      | some o => ret (.pair (o.getD d) (.fn (ML.dSetter d cb).id))
      | none => illTyped
    | _ => illTyped
  | .dSetter d cb => uc cb (if arg != d then .some arg else .none) w
  | .ifSetUpd f =>
    match arg with
    | .none => ret .none
    | .some v => thenPure (uc f v w) fun x _ => ret (.some x)
    | _ => illTyped
  | .ifSetMod f =>
    match arg with
    | .none => ret (.pair .none .none)
    | .some v =>
      thenPure (uc f v w) fun p _ =>
        match p with
        | .pair s o => ret (.pair (.some s) (.some o))
        | _ => illTyped
    | _ => illTyped
  | .neverK =>
    match arg with
    | .deferred dd => prog (IO.deferredGetOf dd (w.deferred dd))
    | _ => illTyped
  | .again i m k d a =>
    match refOf? m k d with
    | some (r, _, _) => prog (opBase i r a 0)
    | none => illTyped
  | .op i m k a => prog (opIO i m k .unit a)
  | .opD i m k d a => if i ≤ 11 then prog (opIO i m k (.some d) a) else illTyped
  | .opNew f n init => prog (factoryIO f n (entries init))

/-! ## Dispatch -/

/-- The environment of a program that uses `MapRef`: these closures, the `Mutex` closures (the
`Deferred` of `neverIO`), and user code `u` (even ids). -/
def dispatch (u : UserEnv) : Nat → Val → View → UserResult :=
  fun id arg v => go u 8 id arg v
where
  go (u : UserEnv) : Nat → Nat → Val → View → UserResult
  | 0, id, arg, v => u.callV id arg v
  | fuel + 1, id, arg, v =>
    match ML.ofId? id with
    | some l => call (go u fuel) l arg v
    | none =>
      match Mutex.ML.ofId? id with
      | some l => Mutex.call l arg v
      | none => u.callV id arg v

def env (u : UserEnv) : UserEnv where
  call id arg refs := dispatch u id arg { refs }
  callV := dispatch u

end CatsEffectInLean.Std.MapRef
