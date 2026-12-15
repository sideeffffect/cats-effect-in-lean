import CatsEffectInLean.Model.Codec
import CatsEffectInLean.Model.Syntax

/-!
# `IOLocal` mirror (Phase 8, batch 8.9, track N4)

Source: Cats Effect v3.7.1, `core/shared/src/main/scala/cats/effect/IOLocal.scala` (`IL`),
`core/shared/src/main/scala/cats/effect/package.scala:82-85` (`IOLocalState`),
`core/shared/src/main/scala/cats/effect/IOFiber.scala:1058-1063` (`Local` in the run loop).

Every `IOLocal` operation is one `IO.Local(f)` (`IO.scala:2318-2321`, tag 22) whose function `f`
maps the fiber's `IOLocalState` to the pair `(newState, result)`. The run loop applies `f` with
**no** `try` (`IOFiber.scala:1061`), unlike every other place where it calls a function
(`Model/Step.lean`, `.local`: a throw is `uncaught`). The functions below mirror the bodies:

* `IOLocal.apply(default)` = `IO(new IOLocalImpl(default))` (`IL:285`): a `Delay` thunk.
* `get` (`IL:152-153`): `state => (state, getOrDefault(state))`.
* `set(value)` (`IL:158-159`): `state => (set(state, value), ())`.
* `reset` (`IL:164-165`): `state => (reset(state), ())`.
* `update(f)` (`IL:170-171`): `state => (set(state, f(getOrDefault(state))), ())`.
* `modify(f)` (`IL:179-183`): `state => { val (a2, b) = f(getOrDefault(state)); (set(state, a2), b) }`.
* `getAndSet(value)` (`IL:195-196`): `state => (set(state, value), getOrDefault(state))`.
* `getAndReset` (`IL:208-209`): `state => (reset(state), getOrDefault(state))`.
* `IOLocalImpl` (`IL:302-309`): `getOrDefault(state) = state.getOrElse(this, default)`,
  `set(state, a) = state.updated(this, a)`, `reset(state) = state - this`.

Not mirrored: `lens` (`IL:241`, `IOLocalLens`), `asLocal`, the thread-local propagation
(`IOLocalPlatform`, a JVM option that is off by default).

Encoding.
* The `IOLocal` object is the value `.fn (LL.obj r d).id` (decision 58: an object is a closure
  reference). `r` is its identity: `new IOLocalImpl` allocates a new object, and the `Map` key is
  the object (reference equality). The model has no object heap, so the thunk of `apply`
  allocates a `Ref` cell (`UserEffect.allocRef .unit`) only to get a fresh number. The cell is
  never read or written (an encoding, not Cats Effect code).
* `IOLocalState` (an immutable `Map[IOLocal[?], Any]`) is the list `.pair (.pair (.ref r) v) rest`,
  ending in any other value; a new fiber starts with `.unit` (the empty map, `Fiber.localState`).
  The order of the entries is not observable (`getOrElse`, `updated` and `-` look up by key).
* A user function `f` of `update`/`modify` is a closure id. The mirror calls it through the
  dispatcher `u` (the same `UserEnv`), so it can raise, emit and depend on the heap. Its effects
  are the effects of the `Local` function. A throw of `f` is a throw of the `Local` function: the
  run loop does not catch it (`IOFiber.scala:1061`).

Closures `LL`, namespace 154 (batch 8.9 allocation 153–154; 153 was already used by
`Props/Phase8/DeferredOnce.lean`, so this module uses only 154).
-/

namespace CatsEffectInLean.Model.IOLocal

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec

/-- The namespace of these closures. -/
def ns : Nat := 154

/-- An ill-typed call (never in a well-typed Scala program). -/
def illErr : Err := { code := 999999, kind := .fatal }

/-- The closures. `r`: the identity of the `IOLocal`, `d`: its default, `f`: a function (closure
id), `a`: a value. -/
inductive LL where
  /-- The `IOLocalImpl` object (a value; never called). -/
  | obj (r : Nat) (d : Val)
  /-- The thunk of `IO(new IOLocalImpl(default))` (`IL:285`). -/
  | newK (d : Val)
  /-- The `Local` function of `get` (`IL:152-153`). -/
  | getF (r : Nat) (d : Val)
  /-- The `Local` function of `set(a)` (`IL:158-159`). -/
  | setF (r : Nat) (d : Val) (a : Val)
  /-- The `Local` function of `reset` (`IL:164-165`). -/
  | resetF (r : Nat) (d : Val)
  /-- The `Local` function of `update(f)` (`IL:170-171`). -/
  | updateF (r : Nat) (d : Val) (f : Nat)
  /-- The `Local` function of `modify(f)` (`IL:179-183`). -/
  | modifyF (r : Nat) (d : Val) (f : Nat)
  /-- The `Local` function of `getAndSet(a)` (`IL:195-196`). -/
  | getAndSetF (r : Nat) (d : Val) (a : Val)
  /-- The `Local` function of `getAndReset` (`IL:208-209`). -/
  | getAndResetF (r : Nat) (d : Val)
  deriving DecidableEq, Repr

/-- The closure value (`Codec.cloVal`, namespace `ns`). -/
def LL.toVal : LL → Val
  | .obj r d => cloVal ns 0 [.ref r, d]
  | .newK d => cloVal ns 1 [d]
  | .getF r d => cloVal ns 2 [.ref r, d]
  | .setF r d a => cloVal ns 3 [.ref r, d, a]
  | .resetF r d => cloVal ns 4 [.ref r, d]
  | .updateF r d f => cloVal ns 5 [.ref r, d, .fn f]
  | .modifyF r d f => cloVal ns 6 [.ref r, d, .fn f]
  | .getAndSetF r d a => cloVal ns 7 [.ref r, d, a]
  | .getAndResetF r d => cloVal ns 8 [.ref r, d]

/-- The inverse of `LL.toVal` on the tag and the fields (namespace already checked). -/
def LL.ofFields : Nat → List Val → Option LL
  | 0, [.ref r, d] => some (.obj r d)
  | 1, [d] => some (.newK d)
  | 2, [.ref r, d] => some (.getF r d)
  | 3, [.ref r, d, a] => some (.setF r d a)
  | 4, [.ref r, d] => some (.resetF r d)
  | 5, [.ref r, d, .fn f] => some (.updateF r d f)
  | 6, [.ref r, d, .fn f] => some (.modifyF r d f)
  | 7, [.ref r, d, a] => some (.getAndSetF r d a)
  | 8, [.ref r, d] => some (.getAndResetF r d)
  | _, _ => none

/-- The closure id (odd: a library closure). -/
def LL.id (l : LL) : Nat := 2 * valToNat l.toVal + 1

/-- The closure as a `Fn`. -/
def LL.fn (l : LL) : Fn := .user l.id

/-- Decode a closure id. -/
def LL.ofId? (id : Nat) : Option LL :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == ns then LL.ofFields tag fs else none
    | none => none
  else none

/-- The identity and the default of an `IOLocal` object id. -/
def objOf? (id : Nat) : Option (Nat × Val) :=
  match LL.ofId? id with
  | some (.obj r d) => some (r, d)
  | _ => none

/-! ## `IOLocalState` (`IL:302-309`) -/

/-- `state.get(this)`. -/
def lookup (r : Nat) : Val → Option Val
  | .pair (.pair (.ref k) v) rest => if k == r then some v else lookup r rest
  | _ => none

/-- `getOrDefault(state) = state.getOrElse(this, default)` (`IL:304-305`). -/
def getOrDefault (r : Nat) (d : Val) (s : Val) : Val := (lookup r s).getD d

/-- `reset(state) = state - this` (`IL:309`). -/
def remove (r : Nat) : Val → Val
  | .pair (.pair (.ref k) v) rest =>
    if k == r then remove r rest else .pair (.pair (.ref k) v) (remove r rest)
  | _ => .unit

/-- `set(state, a) = state.updated(this, a)` (`IL:307`). -/
def updated (r : Nat) (a : Val) (s : Val) : Val := .pair (.pair (.ref r) a) (remove r s)

/-! ## Calls -/

private def ret (v : Val) : UserResult := { out := .ret v }
/-- An ill-typed call. -/
def illTyped : UserResult := { out := .throw illErr }

/-- Run closure `l` on `arg` (the `IOLocalState` for a `Local` function) with view `v`. `u` runs
the user functions of `update` and `modify`. -/
def call (u : Nat → Val → View → UserResult) (l : LL) (arg : Val) (v : View) : UserResult :=
  match l with
  | .obj _ _ => illTyped
  -- `IO(new IOLocalImpl(default))`: a fresh identity (module doc)
  | .newK d => { effects := [.allocRef .unit], out := .ret (.fn (LL.obj v.refs.length d).id) }
  | .getF r d => ret (.pair arg (getOrDefault r d arg))
  | .setF r _ a => ret (.pair (updated r a arg) .unit)
  | .resetF r _ => ret (.pair (remove r arg) .unit)
  | .updateF r d f =>
    -- `(set(state, f(getOrDefault(state))), ())`: a throw of `f` is a throw of this function
    let res := u f (getOrDefault r d arg) v
    match res.out with
    | .ret a2 => { effects := res.effects, out := .ret (.pair (updated r a2 arg) .unit) }
    | .throw e => { effects := res.effects, out := .throw e }
    | .prog _ => illTyped
  | .modifyF r d f =>
    -- `val (a2, b) = f(getOrDefault(state)); (set(state, a2), b)`
    let res := u f (getOrDefault r d arg) v
    match res.out with
    | .ret (.pair a2 b) => { effects := res.effects, out := .ret (.pair (updated r a2 arg) b) }
    | .throw e => { effects := res.effects, out := .throw e }
    | _ => illTyped
  | .getAndSetF r d a => ret (.pair (updated r a arg) (getOrDefault r d arg))
  | .getAndResetF r d => ret (.pair (remove r arg) (getOrDefault r d arg))

/-! ## Terms (public operations for user code, decision 58) -/

/-- `IOLocal(default)` (`IL:285`). -/
def applyIO (d : Val) : IO := .delay (LL.newK d).fn

/-- The operation `i` on the object `(r, d)` with argument `x` (a value, or `.fn f` for
`update`/`modify`): 0 `get`, 1 `set(x)`, 2 `reset`, 3 `update(f)`, 4 `modify(f)`, 5 `getAndSet(x)`,
6 `getAndReset`. Each is one `IO.Local` (`IL:152-209`). -/
def opIO (i : Nat) (r : Nat) (d : Val) (x : Val) : IO :=
  match i, x with
  | 0, _ => .local (LL.getF r d).fn
  | 1, _ => .local (LL.setF r d x).fn
  | 2, _ => .local (LL.resetF r d).fn
  | 3, .fn f => .local (LL.updateF r d f).fn
  | 4, .fn f => .local (LL.modifyF r d f).fn
  | 5, _ => .local (LL.getAndSetF r d x).fn
  | 6, _ => .local (LL.getAndResetF r d).fn
  | _, _ => .error illErr

end CatsEffectInLean.Model.IOLocal
