import CatsEffectInLean.Model.Timeout
import CatsEffectInLean.Model.Outcomes
import CatsEffectInLean.Model.WellFormed
import CatsEffectInLean.Model.IOInstance

/-!
# `timeoutTo` of an uncancelable source never evaluates the fallback (Phase 8, batch 8.7, track N2)

Source (c), Scaladoc sentences read in context (v3.7.1):

* `IO#timeoutTo` (`core/shared/src/main/scala/cats/effect/IO.scala:828-849`): "The resulting
  effect will always wait for the source effect to complete (and to complete its finalizers),
  and will return the source's outcome over sequencing the `fallback`. [...] If the source in
  uncancelable, `fallback` will never be evaluated." (`:840`)
* `IO#timeout` (`IO.scala:795-817`): "If the source effect is uncancelable, a
  `TimeoutException` will never be raised." (`:807`). `timeout` is `timeoutTo` with the fallback
  `IO.defer(IO.raiseError(new TimeoutException(...)))` (`IO.scala:818-823`), so the fallback of
  `timeout` is the raise of the `TimeoutException`.
* The kernel twins `GenTemporal#timeoutTo` and `GenTemporal#timeout`
  (`kernel/shared/src/main/scala/cats/effect/kernel/GenTemporal.scala:73-148`) have the same two
  sentences (`:86`, `:121`) and the same body shape (`:99-106`, `:135-148`); `IO` overrides
  `timeout` with `IO#timeout` (`IO.scala:2035-2043`).

## Statement

The source is `IO.uncancelable(_ => body)` (`IO.scala:1712-1713`): an `Uncancelable` whose body
function `k` is user code (even id) that ignores its `Poll` argument and returns the program
`body` (`IOI.Lam.constProg`). `body` is any user program (it may raise, cancel itself, start
fibers, sleep, never end).

The root program is a harness (namespace `hns`): it allocates `Ref` 0 with `0` (the token; the
first allocation of the run, so its id is `0`), then runs `src.timeoutTo(d, fallback)`, where the
fallback writes `1` into the token. Closure references are capabilities (decision 58): the
fallback code is the token handle `Val.ref 0`, so user code, which never holds `Ref` 0, can name
neither the fallback nor a timeout closure that captures it.

`timeoutToUncancelableNoFallback`: for every user environment that runs the harness and timeout
closures as mirrored (`HEnv`), every user body function `k`, body `body`, duration `d`, and every
run of the replay scheduler (`outcomes`: all fuel values and all `pick` lists), if the user code
is well formed (decision 27), the token is still `0` at the end: the fallback was never
evaluated.

`timeoutToUncancelableNoFallbackPos` (restated in batch 8.8, track N3, review batch 27 C2): for
`0 < d` (ordinary inputs), the token is `0` and the result is the source's outcome: "The resulting
effect will always wait for the source effect to complete (and to complete its finalizers), and
will return the source's outcome over sequencing the `fallback`" (`IO.scala:833-835`). For an
uncancelable source the correct `timeoutTo` is the source itself. `SourceOutcome`: if the run
ends with a root result (`done oc` or `blocked`), then the source alone
(`rootSrc k = IO.ref(0).flatMap(_ => IO.uncancelable(k))`, same environment) has a run with the
same summary, up to the names of runtime objects (`resultKey`: fiber, `Ref`, `Deferred`, poll
and continuation ids in a result value are erased; the `timeoutTo` run allocates two more fibers,
so a fiber handle that `body` returns has another id). The first form had only "token `0`"; a `timeoutTo` that always raises an error or
never runs the source met it (review batch 27: HOLLOW).

Why the summary and not the whole observation: the run stops when the root has an outcome. With
`timeoutTo`, fibers that `body` started can run between the end of the source fiber and the end
of the root (the root is resumed by a callback task); without `timeoutTo` the root ends in the
same task as `body`. So emitted values, `Ref` cells and reports of escaped fibers can differ by
the observation cut, not by `timeoutTo`. For the same reason `SourceOutcome` does not compare
`fatal`, `uncaught` and `aborted` summaries (a fatal error of an escaped fiber).

Third part (batch 8.9, track N4, review batch 28 C2): a `timeoutTo` that always throws a fatal
error met the first two parts. So the statement also says: if the input is plain (`PlainInput`:
the body and every program that user code returns contain no fatal `Error`, no `Local` and no
library closure except the body of `IO.never`, and no user call throws a fatal error), the run
does not end `fatal` or `uncaught`. A correct `timeoutTo` adds no fatal error and no `Local`.
`aborted` is a model stop (an unsupported constructor or an ill-typed runtime call), not a Scala
behaviour, so it is not in the third part.

No other hypothesis. The model has only finite durations (`Nat`, the `Sleep` unit): `handleDuration`
(`GenTemporal.scala:316-323`) takes the finite branch. `IO.sleep(d)` with `d = 0` is `IO.cede`
(`IOFiber.scala:959`, `:979`); the zero duration is a legal `FiniteDuration`.

Observation limit: `outcomes` keeps only runs that stop with a Cats Effect result (`Obs`); the
fallback write is permanent, so a run that wrote the token and then stops shows it.

Model (all mirrored code): `Model/Timeout.lean` (`timeoutTo`), the `IOFiber` mirror with
`RacePair`, `Sleep`, `_cancel`, `_join`, `execR` (`Model/Step.lean`, `Model/Sched.lean`),
`counterMaskModel`, default `Config`.
-/

namespace CatsEffectInLean.Props.Phase8.TimeoutUncancelable

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec

/-- The namespace of the harness closures in `Codec.cloVal` (track N2 allocation 150–154). -/
def hns : Nat := 152

/-- The harness lambdas (library closures, odd ids). -/
inductive HLam where
  /-- The thunk of `IO.ref(0)` (`Ref.unsafe` in a `Delay`): allocate the token cell. -/
  | newCell
  /-- `token => src.timeoutTo(d, fallback)`, with `src = IO.uncancelable(k)`. -/
  | afterCell (k d : Nat)
  /-- The thunk of the fallback: `token.set(1)`. -/
  | write (r : Nat)
  /-- `_ => IO.uncancelable(k)`: the source alone, without `timeoutTo` (the comparison program of
  `timeoutToUncancelableNoFallbackPos`, batch 8.8 track N3). -/
  | afterSrc (k : Nat)
  deriving DecidableEq, Repr

/-- The closure value (`Codec.cloVal`, namespace `hns`). -/
def HLam.toVal : HLam → Val
  | .newCell => cloVal hns 0 []
  | .afterCell k d => cloVal hns 1 [.fn k, .nat d]
  | .write r => cloVal hns 2 [.ref r]
  | .afterSrc k => cloVal hns 3 [.fn k]

/-- The inverse of `HLam.toVal` on the tag and the fields (namespace already checked). -/
def HLam.ofFields : Nat → List Val → Option HLam
  | 0, [] => some .newCell
  | 1, [.fn k, .nat d] => some (.afterCell k d)
  | 2, [.ref r] => some (.write r)
  | 3, [.fn k] => some (.afterSrc k)
  | _, _ => none

/-- The closure id (odd: a library closure). -/
def HLam.id (l : HLam) : Nat := 2 * valToNat l.toVal + 1

/-- The closure as a `Fn`. -/
def HLam.fn (l : HLam) : Fn := .user l.id

/-- Decode a harness closure id. -/
def HLam.ofId? (id : Nat) : Option HLam :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == hns then HLam.ofFields tag fs else none
    | none => none
  else none

/-- The source and fallback codes of the timeout closures (`Model/Timeout.lean`, `srcIO`):
`Val.fn k` is `IO.uncancelable(k)`; `Val.ref r` is the fallback `r.set(1)`. -/
def srcIO : Val → IO
  | .fn k => .uncancelable (.user k)
  | .ref r => .delay (HLam.write r).fn
  | _ => .error { code := 999999, kind := .fatal }

/-- Run one harness closure. -/
def HLam.call (l : HLam) (arg : Val) (v : View) : UserResult :=
  match l, arg with
  | .newCell, _ => { effects := [.allocRef (.nat 0)], out := .ret (.ref v.refs.length) }
  | .afterCell k d, .ref r => { out := .prog (Timeout.timeoutToIO (.fn k) (.ref r) d) }
  | .write r, _ => { effects := [.writeRef r (.nat 1)], out := .ret .unit }
  | .afterSrc k, .ref _ => { out := .prog (.uncancelable (.user k)) }
  | _, _ => { out := .throw { code := 999999, kind := .fatal } }

/-- The id of a timeout closure. -/
def tlamId (l : Timeout.TLam) : Nat := 2 * valToNat l.toVal + 1

/-- The environment runs the harness closures and the timeout closures as mirrored. User code
(even ids) is free. -/
def HEnv (env : UserEnv) : Prop :=
  (∀ (l : HLam) (arg : Val) (v : View), env.callV l.id arg v = HLam.call l arg v) ∧
  (∀ (l : Timeout.TLam) (arg : Val) (v : View), env.callV (tlamId l) arg v = Timeout.call srcIO l arg v)

/-- The library of the statement: the harness and the timeout closures. Each captured handle
must be held (`WF.capOK`), so user code names `afterCell` only with a closure it may name, and
`write r` or a timeout closure with the fallback `Val.ref r` only with a held `Ref` `r`. -/
def isLib (id : Nat) : Bool :=
  isLibId id &&
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) =>
      (k == hns && (HLam.ofFields tag fs).isSome) ||
        (k == Timeout.ns && (Timeout.TLam.ofFields tag fs).isSome)
    | none => false

/-- The `WellFormed` library. -/
@[reducible] def tlib : Lib := Lib.idFree isLib

/-- The root: `IO.ref(0).flatMap(token => IO.uncancelable(k).timeoutTo(d, token.set(1)))`. -/
def root (k d : Nat) : IO := .flatMap (.delay HLam.newCell.fn) (HLam.afterCell k d).fn

/-- The source alone: `IO.ref(0).flatMap(_ => IO.uncancelable(k))`. It allocates the same token
cell and runs the same source, without `timeoutTo`. -/
def rootSrc (k : Nat) : IO := .flatMap (.delay HLam.newCell.fn) (HLam.afterSrc k).fn

/-- The summaries that are an outcome of the root: `done oc` (the root fiber completed with `oc`)
or `blocked` (nothing can run and the root has no outcome). Not `fatal`, `uncaught` or
`aborted`: these come from other fibers or from the runtime, not from the result of
`timeoutTo`. -/
def isRootResult : Summary → Bool
  | .done _ | .blocked => true
  | _ => false

/-- A value with the names of runtime objects erased: fiber, `Ref`, `Deferred`, poll and
continuation ids become `0`, library closure ids (odd; they encode captured handles) become `1`.
User closure ids (even) stay. Two programs allocate their runtime objects in different orders
(the `timeoutTo` run has two more fibers), so a handle in a result is equal only up to its name. -/
def eraseH : Val → Val
  | .pair a b => .pair (eraseH a) (eraseH b)
  | .left v => .left (eraseH v)
  | .right v => .right (eraseH v)
  | .some v => .some (eraseH v)
  | .ocSucceeded v => .ocSucceeded (eraseH v)
  | .fiber _ => .fiber 0
  | .ref _ => .ref 0
  | .deferred _ => .deferred 0
  | .poll _ _ => .poll 0 0
  | .cont _ => .cont 0
  | .fn i => if i % 2 = 0 then .fn i else .fn 1
  | v => v

/-- The root result with the names of runtime objects erased (`eraseH`). -/
def resultKey : Summary → Summary
  | .done (.succeeded v) => .done (.succeeded (eraseH v))
  | s => s

/-- "will return the source's outcome" (`IO.scala:833-835`): if observation `o` ends with a root
result, the source alone (`rootSrc k`) has a run with the same root result, up to the names of
runtime objects (`resultKey`). -/
def SourceOutcome (env : UserEnv) (k : Nat) (o : Obs) : Prop :=
  isRootResult o.summary = true →
    ∃ o', outcomes {} counterMaskModel env (rootSrc k) o' ∧ resultKey o'.summary = resultKey o.summary

/-- A function reference that a plain user program may hold: user code (even id) or a runtime
closure. -/
def plainFn : Fn → Bool
  | .user id => id % 2 == 0
  | .rt _ => true

/-- A plain user program (batch 8.9, track N4, review batch 28 C2): it contains no fatal `Error`,
no `Local` (`IO.scala:2318-2321`; its function runs with no `try`, so any throw is uncaught,
`IOFiber.scala:1058-1063`), and no library closure, except the body of `IO.never` in its
`IOCont` (`Timeout.neverIO`, `IO.scala:1560`). Library closures are left out because the model
calls a library closure with an argument of the wrong type by a fatal error (the model's
ill-typed marker, code `999999`); in Scala the types forbid this call. -/
def plainIO : IO → Bool
  | .error t => t.isNonFatal
  | .delay f => plainFn f
  | .map a f => plainIO a && plainFn f
  | .flatMap a f => plainIO a && plainFn f
  | .attempt a => plainIO a
  | .handleErrorWith a f => plainIO a && plainFn f
  | .onCancel a b => plainIO a && plainIO b
  | .uncancelable f => plainFn f
  | .unmaskRunLoop a _ _ => plainIO a
  | .ioCont f => plainFn f || f == Timeout.TLam.neverBody.fn
  | .start a => plainIO a
  | .racePair a b => plainIO a && plainIO b
  | .evalOn a _ => plainIO a
  | .blocking _ f => plainFn f
  | .local _ => false
  | _ => true

/-- The output of a plain user call: no fatal throw, and a returned program is plain. -/
def plainOut : UserOut → Bool
  | .throw e => e.isNonFatal
  | .prog p => plainIO p
  | .ret _ => true

/-- Ordinary user input for the fatal part of `timeoutToUncancelableNoFallbackPos`: the body is
plain, and no user call (even id) throws a fatal error or returns a program that is not plain.
User code can still raise non-fatal errors, cancel itself, start fibers, sleep and never end. -/
def PlainInput (env : UserEnv) (body : IO) : Prop :=
  plainIO body = true ∧ ∀ (id : Nat) (a : Val) (v : View), id % 2 = 0 → plainOut (env.callV id a v).out = true

/-- The summaries of a fatal error (`onFatalFailure`, `IOFiber.scala:1597`) or an uncaught
exception (`Local`). -/
def isFatalOrUncaught : Summary → Bool
  | .fatal _ | .uncaught _ => true
  | _ => false

/-- `IO.scala:840` / `:807` (module doc): the fallback of `timeoutTo` on an uncancelable source
is never evaluated. -/
def timeoutToUncancelableNoFallback : Prop :=
  ∀ (env : UserEnv) (k : Nat) (body : IO) (d : Nat) (o : Obs),
    HEnv env →
    k % 2 = 0 →
    IOI.Lam.constProg env k body →
    WellFormed tlib [] env (root k d) →
    outcomes {} counterMaskModel env (root k d) o →
    o.refs[0]? = some (.nat 0)

/-- Positive durations (ordinary inputs), with both halves of the Scaladoc (batch 8.8 track N3,
review batch 27 C2): the fallback is never evaluated (`IO.scala:840`, token `0`), and the result is
the source's outcome (`IO.scala:833-835`, `SourceOutcome`). Third part (batch 8.9 track N4, review
batch 28 C2): if the input is plain (`PlainInput`: no user call throws a fatal error), the run does
not end `fatal` or `uncaught`. `SourceOutcome` does not compare these summaries (observation cut),
so without the third part a `timeoutTo` that always throws a fatal error met the statement. -/
def timeoutToUncancelableNoFallbackPos : Prop :=
  ∀ (env : UserEnv) (k : Nat) (body : IO) (d : Nat) (o : Obs),
    0 < d →
    HEnv env →
    k % 2 = 0 →
    IOI.Lam.constProg env k body →
    WellFormed tlib [] env (root k d) →
    outcomes {} counterMaskModel env (root k d) o →
    o.refs[0]? = some (.nat 0) ∧ SourceOutcome env k o ∧
      (PlainInput env body → isFatalOrUncaught o.summary = false)

end CatsEffectInLean.Props.Phase8.TimeoutUncancelable
