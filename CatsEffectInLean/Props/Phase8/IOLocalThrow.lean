import CatsEffectInLean.Model.IOLocal
import CatsEffectInLean.Model.Outcomes

/-!
# An error of the function of `IOLocal#update` / `IOLocal#modify` is the error of the `IO`
(Phase 8, batch 8.9, track N4)

Sources, in the order of `AGENTS.md` (Properties):

* (a) Cats Effect disagreeing with itself. The twin `Ref[IO, A]#update(f)` / `modify(f)`
  (`kernel/shared/src/main/scala/cats/effect/kernel/Ref.scala:99`, `:104`; `IO.ref` gives a
  `SyncRef`, `kernel/jvm-native/src/main/scala/cats/effect/kernel/SyncRef.scala:65-72`, `:86-95`)
  runs `f` inside `F.delay`, so an exception of `f` is the error of the `IO` (`Left(e)` under
  `attempt`; `reproducers/CE-0144`, twin T1). `IOLocal#update(f)` and `modify(f)` are documented with the same
  words: "Modifies the current value using the given update function" (`IOLocal.scala:167-171`),
  "Like `update` but allows the update function to return an output value of type `B`"
  (`:173-183`).
* (b) Undisputed invariant: an exception that user code throws inside an `IO` is caught and
  becomes the `Errored` outcome of the fiber (every user-code call in `IOFiber.runLoop` has
  `try ... catch { case t if UnsafeNonFatal(t) => failed(t, 0) }`, for example
  `core/shared/src/main/scala/cats/effect/IOFiber.scala:280-286`). An exception that leaves the run
  loop is not an outcome: the fiber never completes, so `join`, `attempt`, `guarantee` and every
  waiter hang.

At v3.7.1 the `Local` case of the run loop (`IOFiber.scala:1058-1063`) calls `cur.f(localState)`
with **no** `try`. Each `IOLocal` operation is one `IO.Local` (`IOLocal.scala:152-209`); the
functions of `update` and `modify` call the user function `f` (`:170-171`, `:179-183`). So a
non-fatal exception of `f` leaves the run loop. In the model (`Model/Step.lean`, `.local`) the run
stops `uncaught e`.

## Statement

The root is `IOLocal(d).flatMap(l => l.update(f))` (resp. `l.modify(f)`): `IOLocal(d)` is
`IOLocal.applyIO d` (`IOLocal.scala:285`), the continuation is user code `k` (even id) that
returns the operation on the `IOLocal` object it gets (`OpK`: for every object `(r, d)`,
`k` returns `opIO i r d f`, the mirror of `l.update(f)` / `l.modify(f)`).

For every user environment that runs the `IOLocal` closures as mirrored (`HEnv`), every `k`, user
function `f` (even id), default `d`, and every run of the replay scheduler (`outcomes`: every fuel
and every `pick` list):

1. if `f(d)` returns `w` (a pure function: no effects, the same result for every heap view), the
   run ends `Succeeded(res w)` (`update`: `()`; `modify`: the second component of `w`);
2. if `f(d)` throws a non-fatal error `e` (a pure function that always throws `e`), the run ends
   `Errored(e)`.

The fresh `IOLocal` has no entry in the fiber's state, so `f` gets the default `d`
(`IOLocal.scala:304-305`). A fatal throw of `f` is not in the statement (no claim).

No hypothesis restricts the input: `HEnv` is the mirror, `OpK` is the program, and the two cases
are the two shapes of a pure `f`. The `f` is user code (even id): a function value in Scala is user
code; a library closure as `f` is ill-typed (`userCall`).

`ErrorValueWith op i res` is the same statement for any implementation `op` of the operations;
the registered properties use the mirror `IOLocal.opIO`. The parameter is for the wrong-function
and fixed-twin checks (`Proofs/Phase8/IOLocalThrow.lean`).
-/

namespace CatsEffectInLean.Props.Phase8.IOLocalThrow

open CatsEffectInLean.Model

/-- The user functions that the `IOLocal` closures call (`f` of `update`/`modify`): user code (even
ids). A library closure as `f` is ill-typed. -/
def userCall (env : UserEnv) (id : Nat) (a : Val) (v : View) : UserResult :=
  if id % 2 = 0 then env.callV id a v else IOLocal.illTyped

/-- The environment runs the `IOLocal` closures as mirrored (`Model/IOLocal.lean`, `call`). -/
def HEnv (env : UserEnv) : Prop :=
  ∀ (l : IOLocal.LL) (arg : Val) (v : View), env.callV l.id arg v = IOLocal.call (userCall env) l arg v

/-- User code `k` is `l => l.op(f)` for operation `i` of implementation `op`: for every `IOLocal`
object `(r, d)` it returns the program `op i r d f`. -/
def OpK (op : Nat → Nat → Val → Val → IO) (env : UserEnv) (i k : Nat) (d : Val) (f : Nat) : Prop :=
  ∀ (r : Nat) (v : View), env.callV k (.fn (IOLocal.LL.obj r d).id) v = { out := .prog (op i r d (.fn f)) }

/-- The root: `IOLocal(d).flatMap(k)`. -/
def root (d : Val) (k : Nat) : IO := .flatMap (IOLocal.applyIO d) (.user k)

/-- The result of `update` (`IOLocal.scala:170-171`): `()`. -/
def updRes (_ : Val) : Option Val := some .unit

/-- The result of `modify` (`IOLocal.scala:179-183`): the second component of `f`'s pair. -/
def modRes : Val → Option Val
  | .pair _ b => some b
  | _ => none

/-- The statement for implementation `op`, operation `i` with result function `res` (module doc). -/
def ErrorValueWith (op : Nat → Nat → Val → Val → IO) (i : Nat) (res : Val → Option Val) : Prop :=
  ∀ (env : UserEnv) (k f : Nat) (d : Val) (o : Obs),
    HEnv env →
    k % 2 = 0 →
    f % 2 = 0 →
    OpK op env i k d f →
    outcomes {} counterMaskModel env (root d k) o →
    (∀ w b, res w = some b → (∀ v, env.callV f d v = { out := .ret w }) →
        o.summary = .done (.succeeded b)) ∧
    (∀ e : Err, e.isNonFatal = true → (∀ v, env.callV f d v = { out := .throw e }) →
        o.summary = .done (.errored e))

/-- `IOLocal#update(f)` (`IOLocal.scala:167-171`): the result is `()`, or the error of `f`. -/
def updateErrorValue : Prop := ErrorValueWith IOLocal.opIO 3 updRes

/-- `IOLocal#modify(f)` (`IOLocal.scala:173-183`): the result is the output of `f`, or the error
of `f`. -/
def modifyErrorValue : Prop := ErrorValueWith IOLocal.opIO 4 modRes

end CatsEffectInLean.Props.Phase8.IOLocalThrow
