import CatsEffectInLean.Model.Outcomes
import CatsEffectInLean.Model.WellFormed

/-!
# `Deferred`: `complete` succeeds once, every waiting `get` is woken (Phase 8, batch 8.8, track N3)

Candidate D1. Source (c), Scaladoc sentences read in context (v3.7.1,
`kernel/shared/src/main/scala/cats/effect/kernel/Deferred.scala`):

* the class doc (`:29-48`): "A purely functional synchronization primitive which represents a
  single value which may not yet be available. When created, a `Deferred` is empty. It can then
  be completed exactly once, and never be made empty again. `get` on an empty `Deferred` will
  block until the `Deferred` is completed. `get` on a completed `Deferred` will always
  immediately return its content. `complete(a)` on an empty `Deferred` will set it to `a`,
  notify any and all readers currently blocked on a call to `get`, and return true.
  `complete(a)` on a `Deferred` that has already been completed will not modify its content,
  and return false." (`:33-41`);
* `DeferredSink#complete` (`:245-254`): "If this `Deferred` is empty, sets the current value to
  `a`, and notifies any and all readers currently blocked on a `get`. Returns true. If this
  `Deferred` has already been completed, returns false." (`:246-249`).

`IO.deferred` (`core/shared/src/main/scala/cats/effect/IO.scala:1824`) is `IODeferred`
(`core/shared/src/main/scala/cats/effect/IODeferred.scala:21-80`), the runtime closures
`RtFn.deferred*` of the run-loop mirror (`Model/Step.lean`, `deferredDefer` ... `deferredComplete`,
reviewed in Phase 6; difftest ops `deferredNew`, `deferredGet`, `deferredComplete`).

## Statement

The harness (namespace `dns`, no user code; the values are data) runs a script `sc` of actions in
started fibers, all on one `Deferred` `d`:

* `getter c`: the fiber runs `IO.unit.flatMap(_ => d.get).flatMap(a => emit(Left(a)))`; if
  `c`, the root cancels this fiber after it started all fibers;
* `completer v`: the fiber runs `d.complete(v).flatMap(b => emit(Right((v, b))))`.

The root allocates `d` (`IO.deferred`), starts one fiber per action in script order, cancels the
getters with `c = true` in script order, then joins every fiber in script order, and returns
`()`.

`deferredCompleteOnceWakesAll`: for every environment that runs the harness closures as
mirrored (`DEnv`), every script with at least one completer, and every run of the replay
scheduler (`outcomes`: all fuel values and all `pick` lists), the run

1. ends `Succeeded(())`: every join returns, so no `get` that was not canceled waits forever
   (no lost wake-up: "notify any and all readers");
2. has exactly one `Right((v, true))` event: one `complete` returns true ("completed exactly
   once", "return true" / "return false");
3. has for every `Left(a)` event a `Right((a, true))` event: every `get` returns the value of the
   `complete` that returned true ("set it to `a`", "return its content").

The `AsyncDeferred` twin (`Deferred.scala:90-190`, used by `Deferred.unsafe`, `Deferred.in` and
by `Deferred[F]` for an `F` whose `deferred` is the kernel default) has no Lean mirror; the track
N3 note records the real-library check of the twin.
-/

namespace CatsEffectInLean.Props.Phase8.DeferredOnce

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec

/-- The namespace of the harness closures in `Codec.cloVal` (track N3 allocation 153–154). -/
def dns : Nat := 153

/-- One action of the script. -/
inductive Act where
  /-- A fiber that runs `d.get`; `cancel`: the root cancels it after all fibers started. -/
  | getter (cancel : Bool)
  /-- A fiber that runs `d.complete(v)`. -/
  | completer (v : Nat)
  deriving DecidableEq, Repr

/-- The code of an action. -/
def Act.toVal : Act → Val
  | .getter c => .left (.bool c)
  | .completer v => .right (.nat v)

/-- The code of a list (`none` = empty, `some (head, tail)`). -/
def lstVal : List Val → Val
  | [] => .none
  | x :: xs => .some (.pair x (lstVal xs))

/-- The inverse of `lstVal` (structural on the value). -/
def lstOf : Val → Option (List Val)
  | .none => some []
  | .some (.pair x t) => (lstOf t).map (x :: ·)
  | _ => none

/-- The harness lambdas (library closures, odd ids). -/
inductive DLam where
  /-- The thunk of `IO.deferred` (`new IODeferred` in a `Delay`). -/
  | newD
  /-- `d => start the fibers of the script`: the script code `sc`. -/
  | afterD (sc : Val)
  /-- `f => go on`: the started fiber `f` of action `a`; the rest of the script `rest`; the
  started fibers so far `acc` (newest first: `(fiber, action)` pairs). -/
  | afterStart (d : Val) (a : Val) (rest : Val) (acc : Val)
  /-- `_ => d.get.flatMap(emitGot)`: the body of a getter after `IO.unit`. -/
  | getK (d : Val)
  /-- `a => IO(emit(Left(a)))` (a `flatMap` function: it returns a program). -/
  | emitGot
  /-- `b => emit(Right((v, b)))`. -/
  | emitCmp (v : Nat)
  /-- `_ => the next cancel`: the fibers still to cancel `cs`, then the fibers to join `js`. -/
  | cancelNext (cs : Val) (js : Val)
  /-- `_ => the next join`: the fibers still to join `js`. -/
  | joinNext (js : Val)
  /-- `_ => IO.unit`. -/
  | unitK
  deriving DecidableEq, Repr

/-- The closure value (`Codec.cloVal`, namespace `dns`). -/
def DLam.toVal : DLam → Val
  | .newD => cloVal dns 0 []
  | .afterD sc => cloVal dns 1 [sc]
  | .afterStart d a rest acc => cloVal dns 2 [d, a, rest, acc]
  | .getK d => cloVal dns 3 [d]
  | .emitGot => cloVal dns 4 []
  | .emitCmp v => cloVal dns 5 [.nat v]
  | .cancelNext cs js => cloVal dns 6 [cs, js]
  | .joinNext js => cloVal dns 7 [js]
  | .unitK => cloVal dns 8 []

/-- The inverse of `DLam.toVal` on the tag and the fields (namespace already checked). -/
def DLam.ofFields : Nat → List Val → Option DLam
  | 0, [] => some .newD
  | 1, [sc] => some (.afterD sc)
  | 2, [d, a, rest, acc] => some (.afterStart d a rest acc)
  | 3, [d] => some (.getK d)
  | 4, [] => some .emitGot
  | 5, [.nat v] => some (.emitCmp v)
  | 6, [cs, js] => some (.cancelNext cs js)
  | 7, [js] => some (.joinNext js)
  | 8, [] => some .unitK
  | _, _ => none

/-- Decode a harness closure id. -/
def DLam.ofId? (id : Nat) : Option DLam :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == dns then DLam.ofFields tag fs else none
    | none => none
  else none

/-- The closure id (odd: a library closure). -/
def DLam.id (l : DLam) : Nat := 2 * valToNat l.toVal + 1

/-- The closure as a `Fn`. -/
def DLam.fn (l : DLam) : Fn := .user l.id

/-- The program of one action in its fiber. -/
def actIO (d : Val) : Val → IO
  | .left (.bool _) => .flatMap (.pure .unit) (DLam.getK d).fn
  | .right (.nat v) =>
    match d with
    | .deferred i => .flatMap (.delay (.rt (.deferredComplete i (.nat v)))) (DLam.emitCmp v).fn
    | _ => .error { code := 999999, kind := .fatal }
  | _ => .error { code := 999999, kind := .fatal }

/-- The program after the fibers of `acc` (newest first) started and the script part `rest`
is still to start. -/
def goIO (d : Val) (rest acc : Val) : IO :=
  match rest with
  | .some (.pair a r) => .flatMap (.start (actIO d a)) (DLam.afterStart d a r acc).fn
  | _ =>
    -- all started: cancel the flagged getters, then join all, in script order
    let started := ((lstOf acc).getD []).reverse
    let cs := started.filter (fun p => match p with | .pair _ (.left (.bool true)) => true | _ => false)
    .flatMap (.pure .unit) (DLam.cancelNext (lstVal cs) (lstVal started)).fn

/-- Run one harness closure (the mirror). -/
def DLam.call (l : DLam) (arg : Val) (v : View) : UserResult :=
  match l, arg with
  | .newD, _ => { effects := [.allocDeferred], out := .ret (.deferred v.deferreds.length) }
  | .afterD sc, d => { out := .prog (goIO d sc .none) }
  | .afterStart d a rest acc, f => { out := .prog (goIO d rest (.some (.pair (.pair f a) acc))) }
  | .getK (.deferred i), _ => { out := .prog (.flatMap (IO.deferredGetOf i (v.deferred i)) DLam.emitGot.fn) }
  | .emitGot, a => { effects := [.emit (.left a)], out := .prog (.pure .unit) }
  | .emitCmp n, b => { effects := [.emit (.right (.pair (.nat n) b))], out := .prog (.pure .unit) }
  | .cancelNext cs js, _ =>
    match cs with
    | .some (.pair (.pair (.fiber f) _) r) =>
      { out := .prog (.flatMap (IO.cancelOf f (v.outcome f)) (DLam.cancelNext r js).fn) }
    | _ => { out := .prog (.flatMap (.pure .unit) (DLam.joinNext js).fn) }
  | .joinNext js, _ =>
    match js with
    | .some (.pair (.pair (.fiber f) _) r) =>
      { out := .prog (.flatMap (IO.joinOf f (v.outcome f)) (DLam.joinNext r).fn) }
    | _ => { out := .prog (.pure .unit) }
  | .unitK, _ => { out := .prog (.pure .unit) }
  | _, _ => { out := .throw { code := 999999, kind := .fatal } }

/-- The environment runs the harness closures as mirrored. -/
def DEnv (env : UserEnv) : Prop :=
  ∀ (l : DLam) (arg : Val) (v : View), env.callV l.id arg v = DLam.call l arg v

/-- The root: `IO.deferred.flatMap(d => script)`. -/
def root (sc : List Act) : IO := .flatMap (.delay DLam.newD.fn) (DLam.afterD (lstVal (sc.map Act.toVal))).fn

/-- `true` for an event `Right((v, true))` (a `complete` that returned true). -/
def isWin : Val → Bool
  | .right (.pair _ (.bool true)) => true
  | _ => false

/-- The claim on one observation (module doc, items 1–3). -/
def Claim (o : Obs) : Prop :=
  o.summary = .done (.succeeded .unit) ∧
  (o.out.filter isWin).length = 1 ∧
  ∀ a, .left a ∈ o.out → .right (.pair a (.bool true)) ∈ o.out

/-- The script has at least one completer. -/
def HasCompleter (sc : List Act) : Prop := ∃ v, Act.completer v ∈ sc

/-- `Deferred.scala:33-41`, `:246-249` (module doc). -/
def deferredCompleteOnceWakesAll : Prop :=
  ∀ (env : UserEnv) (sc : List Act) (o : Obs),
    DEnv env →
    HasCompleter sc →
    outcomes {} counterMaskModel env (root sc) o →
    Claim o

end CatsEffectInLean.Props.Phase8.DeferredOnce
