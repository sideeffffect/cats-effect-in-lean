import Difftest.Closure
import CatsEffectInLean.Model.Syntax
import CatsEffectInLean.Model.Resource
import CatsEffectInLean.Model.Timeout
import CatsEffectInLean.Model.Race
import CatsEffectInLean.Model.Bracket
import CatsEffectInLean.Model.ParTraverse
import CatsEffectInLean.Model.Memoize
import CatsEffectInLean.Model.ResourceUse
import CatsEffectInLean.Model.ResourceGuarantee
import CatsEffectInLean.Std.Queue
import CatsEffectInLean.Std.QueueFactory
import CatsEffectInLean.Model.Mutex
import CatsEffectInLean.Std.AtomicCell
import CatsEffectInLean.Std.CountDownLatch
import CatsEffectInLean.Std.CyclicBarrier
import CatsEffectInLean.Std.Supervisor
import CatsEffectInLean.Std.Dispatcher
import CatsEffectInLean.Std.Hotswap
import CatsEffectInLean.Std.PQueue
import CatsEffectInLean.Std.MapRef
import CatsEffectInLean.Model.IOLocal

/-!
# Translation: difftest program → `Model.IO` + user environment

`tr p node env` builds the `IO` term that `Interp.run(p, env)` builds in Scala
(`difftest/src/main/scala/cats/effect/difftest/Interp.scala`), with the same constructor
nesting. The spec table is in `wiki/methodology/difftest-program-format.md`. Citations of the
form `IO.scala:N` are `core/shared/src/main/scala/cats/effect/IO.scala` at `v3.7.1`.

Every Scala lambda becomes a closure `Fn.user (Clo.encode ⟨node, lam, vals⟩)`
(`Difftest/Closure.lean`). `denv p` gives the meaning of all closures of program `p`;
`userEnv p` is the `Model.UserEnv` for the step function.

## Eager and lazy construction

Scala builds some sub-terms eagerly (when the outer term is built), and the model rebuilds them
inside a closure when the closure runs. For the ops that this file supports, building a term has
no side effect and reads no mutable state, so both give the same term. The one difference:
a `TypeError` during construction. Where Scala builds eagerly (`onCancel.fin`,
`guaranteeCase.e`), `tr` also builds the sub-term eagerly to raise the error at the same point.

## State read at construction

`tr` takes the `View` of the moment when Scala builds the term: `fib.join`/`fib.cancel` read the
fiber outcome (`IO.joinOf`/`IO.cancelOf`), `deferred.get` reads the cell (`IO.deferredGetOf`).
Where Scala builds a sub-term eagerly and the model builds it later in a closure, the closure
captures a snapshot (`snapVal`).

## Ops the model cannot express yet

None (`unsupportedReason`). `racePair` and `sleep` run on the `RacePair` and `Sleep` mirrors
of the step function. Format v1: `timeoutTo` with a user fallback runs on
`Timeout.timeoutToIO` (since 2026-11-10; before, it was `unsupported`).

## Format v1: library mirrors

* `timeout e ms` is `Timeout.timeoutIO src ms` (`Model/Timeout.lean`). The source `I(e)` is
  the code `src` of a `timeoutSrc` closure value (node, snapshot, environment); `srcIO`
  (`Difftest/Env.lean`) builds it. `timeoutTo e ms fb` is `Timeout.timeoutToIO src c ms`; the
  fallback `I(fb)` is the code `c` of a `timeoutFb` closure value.
* The queue ops are the `Std/Queue.lean` terms (`newIO`, `offerIO`, `takeIO`, `tryTakeIO`),
  plus the `Map` of the interpreter (`.as(VUnit)`, the `Option` selection, the handle).
* `allocatedCase res` is `Resource.allocatedCase R res` (`Model/Resource.lean`), then
  `.map(_._1)`. `R : Resource.REnv` gives the meaning of the resource codes (`renvOf`): `bind`,
  `acquire` and `release` translate the sub-program of the node in the code. These functions
  take no `View`, so a program inside a resource node must not read state when it is built
  (`Prog.resViewFree`; otherwise the case is `unsupported`).
* `IdPoll`. `SyncStep.interpret` calls an `uncancelable` body with `idPollVal = poll 0 0`
  (`Model/SyncStep.lean`), and `IdPoll(fa) = fa` (`IO.scala:2391-2393`). Real `poll` ids
  start at 1. So `poll` with mask id 0 is the identity here (`pollTerm`).
-/

namespace Difftest

open CatsEffectInLean.Model

/-! ## Trace events (`Interp.scala` `h.emit`) -/

/-- A trace event. `asyncReg`/`cb` hold the `ContState` id as a stand-in for the Scala async
id; the runner renumbers them by first `asyncReg`, which gives the Scala numbering
(`Harness.newAsync` counts registrations). `handle` is internal (not printed): it marks
the point where Scala's `h.fiberHandle` gives a fiber its handle, so the runner can
renumber model fiber ids into Scala handles. -/
inductive TraceEv where
  | call (fn : Nat) (arg : Val)
  | finOnCancel (tag : Nat)
  | finAsync (tag : Nat)
  | finGuaranteeCase (tag : Nat) (oc : Val)
  | set (ref : Nat) (v : Val)
  | complete (deferred : Nat) (v : Val) (ok : Bool)
  | asyncReg (async : Nat)
  | cb (async : Nat) (i : Nat)
  | handle (fiber : Nat)
  /-- Internal (not printed): callback `i` of the `async` with `ContState` `async` is a `later`
  callback. Its task (`Task.cb`) gets the label `cb<id>.<i>`. -/
  | cbLater (async : Nat) (i : Nat)
  /-- `ec.reportFailure(t)` from user code (`reportError`, `IO.scala:967-971`). Printed in the
  `failures` list, not in the trace. -/
  | failure (e : Err)
  /-- Internal (not printed): `h.newRef` gives the `Ref` with model cell id `ref` its handle
  (format v1: queue cells share the model cell ids, so the glue renumbers). -/
  | refH (ref : Nat)
  /-- Internal (not printed): `h.newQueue` gives the queue with buffer cell `buf` its handle. -/
  | queueH (buf : Nat)
  /-- Format v2: a `guarantee` (`op = 0`), `bracket` (1), `bracketCase` (2) or `bracketFull` (3)
  finalizer starts; `oc` for the last two. -/
  | finV2 (op : Nat) (tag : Nat) (oc : Option Val)
  /-- Internal (not printed): `h.newDeferred` gives the `Deferred` with model cell id `d` its
  handle (format v2: the `memoize` mirror makes model `Deferred` cells too). -/
  | deferredH (d : Nat)
  /-- Internal (not printed): `h.newMemo` gives the memo with state cell `r` its handle. -/
  | memoH (r : Nat)
  /-- Internal (not printed; Phase 7, track S): `h.newSem` gives the semaphore with state cell `q`
  its handle. -/
  | semH (q : Nat)
  /-- Internal (not printed; Phase 7, track S): `h.newMutex` gives the mutex with queue cell `q`
  its handle. -/
  | mutexH (q : Nat)
  /-- Internal (not printed; Phase 7, track V): `h.fiberHandle` gives the `Supervisor` restart
  wrapper with closure id `w` its fiber handle. -/
  | wrapH (w : Nat)
  deriving DecidableEq, Repr

/-- A trace event as a model value, for `UserEffect.emit`. Tag first. -/
def TraceEv.toVal : TraceEv → Val
  | .call fn arg => .pair (.nat 0) (.pair (.nat fn) arg)
  | .finOnCancel tag => .pair (.nat 1) (.nat tag)
  | .finAsync tag => .pair (.nat 2) (.nat tag)
  | .finGuaranteeCase tag oc => .pair (.nat 3) (.pair (.nat tag) oc)
  | .set ref v => .pair (.nat 4) (.pair (.nat ref) v)
  | .complete d v ok => .pair (.nat 5) (.pair (.nat d) (.pair v (.bool ok)))
  | .asyncReg a => .pair (.nat 6) (.nat a)
  | .cb a i => .pair (.nat 7) (.pair (.nat a) (.nat i))
  | .handle f => .pair (.nat 8) (.nat f)
  | .cbLater a i => .pair (.nat 9) (.pair (.nat a) (.nat i))
  | .failure e => .pair (.nat 10) (.err e)
  | .refH r => .pair (.nat 11) (.nat r)
  | .queueH b => .pair (.nat 12) (.nat b)
  | .finV2 op tag oc => .pair (.nat 13) (.pair (.nat op) (.pair (.nat tag)
      (match oc with | some o => .some o | none => .none)))
  | .deferredH d => .pair (.nat 14) (.nat d)
  | .memoH r => .pair (.nat 15) (.nat r)
  | .semH q => .pair (.nat 60) (.nat q)
  | .mutexH q => .pair (.nat 61) (.nat q)
  | .wrapH w => .pair (.nat 80) (.nat w)

/-- The inverse of `TraceEv.toVal`. -/
def TraceEv.ofVal? : Val → Option TraceEv
  | .pair (.nat 0) (.pair (.nat fn) arg) => some (.call fn arg)
  | .pair (.nat 1) (.nat tag) => some (.finOnCancel tag)
  | .pair (.nat 2) (.nat tag) => some (.finAsync tag)
  | .pair (.nat 3) (.pair (.nat tag) oc) => some (.finGuaranteeCase tag oc)
  | .pair (.nat 4) (.pair (.nat ref) v) => some (.set ref v)
  | .pair (.nat 5) (.pair (.nat d) (.pair v (.bool ok))) => some (.complete d v ok)
  | .pair (.nat 6) (.nat a) => some (.asyncReg a)
  | .pair (.nat 7) (.pair (.nat a) (.nat i)) => some (.cb a i)
  | .pair (.nat 8) (.nat f) => some (.handle f)
  | .pair (.nat 9) (.pair (.nat a) (.nat i)) => some (.cbLater a i)
  | .pair (.nat 10) (.err e) => some (.failure e)
  | .pair (.nat 11) (.nat r) => some (.refH r)
  | .pair (.nat 12) (.nat b) => some (.queueH b)
  | .pair (.nat 13) (.pair (.nat op) (.pair (.nat tag) .none)) => some (.finV2 op tag none)
  | .pair (.nat 13) (.pair (.nat op) (.pair (.nat tag) (.some o))) => some (.finV2 op tag (some o))
  | .pair (.nat 14) (.nat d) => some (.deferredH d)
  | .pair (.nat 15) (.nat r) => some (.memoH r)
  | .pair (.nat 60) (.nat q) => some (.semH q)
  | .pair (.nat 61) (.nat q) => some (.mutexH q)
  | .pair (.nat 80) (.nat w) => some (.wrapH w)
  | _ => none

/-! ## Construction-time snapshot

Scala builds some sub-terms when the outer term is built (`onCancel` finalizer, the `this` of
`guaranteeCase`, the `async` finalizer at registration). Building reads mutable state in two
places: `fib.join`/`fib.cancel` read `_join`/`_cancel` (`IOFiber.scala:197-207`) and
`deferred.get` reads `cell` (`IODeferred.scala:71`). The model builds these sub-terms later,
inside a closure. So the closure captures a snapshot of that state (fiber outcomes and
`Deferred` cells) as a `Val`, taken when Scala builds the term. -/

/-- An outcome value back as an `Outcome`. -/
def outcomeOfVal? : Val → Option Outcome
  | .ocSucceeded v => some (.succeeded v)
  | .ocErrored e => some (.errored e)
  | .ocCanceled => some .canceled
  | _ => none

/-- A list of optional values as one `Val` (right-nested pairs, `unit` at the end). -/
def optListVal : List (Option Val) → Val
  | [] => .unit
  | x :: xs => .pair (match x with | some v => .some v | none => .none) (optListVal xs)

/-- The inverse of `optListVal`. -/
def optListOfVal : Val → List (Option Val)
  | .pair (.some v) rest => some v :: optListOfVal rest
  | .pair _ rest => none :: optListOfVal rest
  | _ => []

/-- The snapshot of a view: fiber outcomes and `Deferred` cells. `Ref` cells are not read
when a term is built (`Ref.get` is `F.delay(ar.get)`, `SyncRef.scala:30`). -/
def snapVal (v : View) : Val :=
  .pair (optListVal (v.outcomes.map (·.map Outcome.toVal))) (optListVal v.deferreds)

/-- The view of a snapshot (no `Ref` cells). -/
def snapView : Val → View
  | .pair os ds =>
    { outcomes := (optListOfVal os).map (·.bind outcomeOfVal?), deferreds := optListOfVal ds }
  | _ => {}

/-- The result of one closure call: the model result, plus what the model cannot hold yet:
trace events and `reportFailure` calls (in order). -/
structure DResult where
  base : UserResult
  trace : List TraceEv := []
  failures : List Err := []
  deriving Repr

/-- A harness error result. -/
def DResult.harness : DResult := { base := { out := .throw harnessErr } }

/-! ## User function table (`UserFns.scala`) -/

/-- `UserFns(fn, v)` (`difftest/.../UserFns.scala:24-35`). -/
def userFn (fn : Nat) (v : Val) : Except Err Val :=
  match fn, v with
  | 0, x => .ok x
  | 1, _ => .ok .unit
  | 2, .nat n => .ok (.nat (n + 1))
  | 3, .nat c => .error (userErr c)
  | 4, x => .ok (.pair x x)
  | 5, .nat n => .ok (.pair (.nat (n + 1)) (.nat n))
  | 6, .bool b => .ok (.bool (!b))
  | 7, .nat n => .ok (.bool (n == 0))
  | 8, .pair a _ => .ok a
  | 9, .pair _ b => .ok b
  -- Phase 7, track M: functions on `Option` values (`VLeft(VUnit)` = `None`, `VRight(v)` = `Some(v)`)
  | 10, .left _ => .ok (.right (.nat 0))
  | 10, .right (.nat n) => .ok (.right (.nat (n + 1)))
  | 11, .left _ | 11, .right _ => .ok (.left .unit)
  | 12, .left x => .ok (.pair (.right (.nat 0)) (.left x))
  | 12, .right (.nat n) => .ok (.pair (.right (.nat (n + 1))) (.right (.nat n)))
  | 13, .left x => .ok (.pair (.left .unit) (.left x))
  | 13, .right x => .ok (.pair (.left .unit) (.right x))
  | 14, .left _ => .error (userErr 0)
  | 14, .right (.nat c) => .error (userErr c)
  | _, _ => .error typeErr

/-- `call(fn, v)` (`Interp.scala` `call`): emit `call`, then apply. -/
def callUser (fn : Nat) (v : Val) : DResult :=
  { base := { out := match userFn fn v with | .ok r => .ret r | .error e => .throw e },
    trace := [.call fn v] }

/-! ## Translation -/

/-- Why a translation stops. -/
inductive TrErr where
  /-- Scala throws `TypeError` while it builds the term. -/
  | typeError
  /-- The model cannot express this op yet. -/
  | unsupported (op : String)
  /-- Scala throws this user error while it builds the term (Phase 8, track N5: `rThrow`). -/
  | userThrow (e : Err)
  deriving DecidableEq, Repr

/-- What the model lacks for each unsupported op. Every op of formats v0 and v1 runs on the
model. -/
def unsupportedReason : String → String
  | _ => "unknown"

/-- `⟦a⟧`. -/
def atomVal (env : List Val) : Atom → Except TrErr Val
  | .lit v => .ok v
  | .var i => match env[i]? with
    | some v => .ok v
    | none => .error .typeError

/-- `queueOf` (`Interp.scala`): the queue of an atom. A queue is the model cell id of its
buffer (`Std.Queue`), a `Val.ref`. -/
def queueId (env : List Val) (a : Atom) : Except TrErr Nat := do
  match ← atomVal env a with
  | .ref i => pure i
  | _ => throw .typeError

/-- `queueOf` for the format-v2 queue ops (track Q): the queue object reference `Val.fn o` of
`Std/QueueFactory.lean`. -/
def queueObj (env : List Val) (a : Atom) : Except TrErr Nat := do
  match ← atomVal env a with
  | .fn o => if (CatsEffectInLean.Std.QueueFactory.famOf o).isSome then pure o else throw .typeError
  | _ => throw .typeError

/-- `dqOf` (`Interp.scala`, track D): the dequeue object id of an atom (`Val.fn o`, `Std/Dequeue.lean`). -/
def dqObj (env : List Val) (a : Atom) : Except TrErr Nat := do
  match ← atomVal env a with
  | .fn o => if (CatsEffectInLean.Std.Dequeue.objOf? o).isSome then pure o else throw .typeError
  | _ => throw .typeError

/-- `pqOf` (`Interp.scala`, track D): the priority queue object id of an atom. -/
def pqObj (env : List Val) (a : Atom) : Except TrErr Nat := do
  match ← atomVal env a with
  | .fn o => if (CatsEffectInLean.Std.PQueue.objOf? o).isSome then pure o else throw .typeError
  | _ => throw .typeError

/-- `listOf` (`Interp.scala`, track D). -/
def listOfV (x : Val) : Except TrErr (List Val) :=
  match CatsEffectInLean.Model.Codec.unlistV x with
  | some l => pure l
  | none => throw .typeError

/-- `maxN` (`Interp.scala`, track D): `0` is `None`. -/
def maxNV (x : Val) : Except TrErr Nat :=
  match x with
  | .nat n => pure n
  | _ => throw .typeError

/-- The dequeue operation of index `i` (`Interp.dqOp`) with argument `x`. -/
def dqOpOf (i : Nat) (x : Val) : Except TrErr CatsEffectInLean.Std.Dequeue.DOp :=
  match i with
  | 0 => pure (.offer false x) | 1 => pure (.offer true x)
  | 2 => pure (.tryOffer false x) | 3 => pure (.tryOffer true x)
  | 4 => pure (.take true) | 5 => pure (.take false)
  | 6 => pure (.tryTake true) | 7 => pure (.tryTake false)
  | 8 => pure .reverse | 9 => pure .size
  | 10 => .tryOfferN false <$> listOfV x | 11 => .tryOfferN true <$> listOfV x
  | 12 => .tryTakeN true <$> maxNV x | _ => .tryTakeN false <$> maxNV x

/-- The priority queue operation of index `i` (`Interp.pqOp`) with argument `x`. -/
def pqOpOf (i : Nat) (x : Val) : Except TrErr CatsEffectInLean.Std.PQueue.POp :=
  match i with
  | 0 => pure (.offer x) | 1 => pure (.tryOffer x) | 2 => pure .take | 3 => pure .tryTake
  | 4 => pure .size | 5 => .tryOfferN <$> listOfV x | _ => .tryTakeN <$> maxNV x

/-- The result map of `Interp.dqOp` operation `i` (`none`: no map, `take*`). -/
def dqConv : Nat → Option Lam
  | 0 | 1 | 8 => some .asUnit
  | 2 | 3 => some .qBool
  | 4 | 5 => none
  | 6 | 7 => some .optEither
  | 9 => some .qNat
  | _ => some .ptList

/-- The result map of `Interp.pqOp` operation `i`. -/
def pqConv : Nat → Option Lam
  | 0 => some .asUnit
  | 1 => some .qBool
  | 2 => none
  | 3 => some .optEither
  | 4 => some .qNat
  | _ => some .ptList

/-- The factory of `qNew` kind index `i` (`Prog.qKinds`). -/
def qKindOf (i cap : Nat) : CatsEffectInLean.Std.QueueFactory.QKind :=
  match i with
  | 0 => .bounded cap | 1 => .dropping cap | 2 => .circular cap | 3 => .synchronous
  | 4 => .unbounded | 5 => .boundedConc cap | 6 => .unboundedConc | _ => .droppingConc cap

/-- `semOf` (`Interp.scala`, Phase 7 track S): the semaphore object id of an atom (a reference
to `Semaphore.SL.obj q`). -/
def semObj (env : List Val) (a : Atom) : Except TrErr Nat := do
  match ← atomVal env a with
  | .fn k => if (Semaphore.semRef? k).isSome then pure k else throw .typeError
  | _ => throw .typeError

/-- `hsOf` (`Interp.scala`, Phase 7 track H): `(opt, isHotswap, s, st, v)` of a hotswap value;
`opt`: kind 1 (`pair (nat 1) h`, the `use` function of `hsUse`). -/
def hsAtom? (x : Val) : Option (Bool × Bool × Nat × Nat × Nat) :=
  match x with
  | .pair (.nat 1) h =>
    match CatsEffectInLean.Std.Hotswap.objOf? h with
    | some (false, s, st, v) => some (true, false, s, st, v)
    | _ => none
  | h => (CatsEffectInLean.Std.Hotswap.objOf? h).map fun (isH, s, st, v) => (false, isH, s, st, v)

/-- `mutexOf` (`Interp.scala`, Phase 7 track S): the mutex object id of an atom. -/
def mutexObj (env : List Val) (a : Atom) : Except TrErr Nat := do
  match ← atomVal env a with
  | .fn k => if (Mutex.mutexRef? k).isSome then pure k else throw .typeError
  | _ => throw .typeError

/-- `cellOf` (`Interp.scala`, Phase 7 track A): the cell object id of an atom (a reference to
`AtomicCell.AL.obj`). -/
def cellObj (env : List Val) (a : Atom) : Except TrErr Nat := do
  match ← atomVal env a with
  | .fn k => if (CatsEffectInLean.Std.AtomicCell.cellOf? k).isSome then pure k else throw .typeError
  | _ => throw .typeError

/-- Phase 8, track N4: `localOf` (`Interp.scala`): the identity and default of an `IOLocal`
object (a reference to `IOLocal.LL.obj`). -/
def localObj (env : List Val) (a : Atom) : Except TrErr (Nat × Val) := do
  match ← atomVal env a with
  | .fn k =>
    match CatsEffectInLean.Model.IOLocal.objOf? k with
    | some o => pure o
    | none => throw .typeError
  | _ => throw .typeError

/-- Phase 7, track M: `mapRefOf` (`Interp.scala`): the `MapRef` object id of an atom. -/
def mapRefObj (env : List Val) (a : Atom) : Except TrErr Nat := do
  match ← atomVal env a with
  | .fn k => if (CatsEffectInLean.Std.MapRef.objOf? k).isSome then pure k else throw .typeError
  | _ => throw .typeError

/-- `keyOf` (`Interp.scala`): an `Int` key (`VNat(n)`, `n ≤ Int.MaxValue`). -/
def mrKey (env : List Val) (a : Atom) : Except TrErr Nat := do
  match ← atomVal env a with
  | .nat k => if k ≤ maxLimit then pure k else throw .typeError
  | _ => throw .typeError

/-- The default of `withDefaultValue` as the mirror's argument (`.unit`: none). -/
def mrDflt (env : List Val) : Option Atom → Except TrErr Val
  | some a => do pure (.some (← atomVal env a))
  | none => pure .unit

/-- `optVal` (`Interp.scala`): `None` ↦ `VLeft(VUnit)`, `Some(v)` ↦ `VRight(v)`. -/
def mrOptEnc : Val → Val
  | .none => .left .unit
  | .some v => .right v
  | x => x

/-- `valOpt` (`Interp.scala`): the inverse of `optVal` (`none`: a `TypeError`). -/
def mrOptDec? : Val → Option Val
  | .left .unit => some .none
  | .right v => some (.some v)
  | _ => none

/-- `valOpt` at build time (a `TypeError` for another shape). -/
def mrValOpt (x : Val) : Except TrErr Val :=
  match mrOptDec? x with
  | some o => pure o
  | none => throw .typeError

/-- `setterOf` (`Interp.scala`): the setter closure of an atom and whether it takes an `Option`
(every setter except the one of a `withDefaultValue` ref). -/
def setterOf (env : List Val) (a : Atom) : Except TrErr (Nat × Bool) := do
  match ← atomVal env a with
  | .fn sid =>
    match CatsEffectInLean.Std.MapRef.ML.ofId? sid with
    | some (.cSetter ..) | some (.lensSetter ..) => pure (sid, true)
    | some (.dSetter ..) => pure (sid, false)
    | _ => throw .typeError
  | _ => throw .typeError

/-- `poll(io)` with the poll value `(m, f)`: `UnmaskRunLoop(io, m, f)` (`IOFiber.scala:564-567`),
or `io` for the `IdPoll` of `syncStep` (mask id 0, `IO.scala:2391-2393`). -/
def pollTerm (io : IO) (m f : Nat) : IO := if m == 0 then io else .unmaskRunLoop io m f

/-- `refOf` (`Interp.scala`): the ref id of an atom. -/
def refId (env : List Val) (a : Atom) : Except TrErr Nat := do
  match ← atomVal env a with
  | .ref i => pure i
  | _ => throw .typeError

/-- `ocVal(oc)` as an `IO` term (`Interp.scala` `ocVal`). `oc` is an outcome value. -/
def ocValTerm (node : Nat) : Val → IO
  | .ocSucceeded v => .map (.pure v) (clo node .succFn [])
  | .ocErrored e => .pure (.ocErrored e)
  | _ => .pure .ocCanceled

/-- `finalizer(oc)` of `guaranteeCase` (`Interp.scala`):
`ocVal(oc).flatMap(o => IO.delay(emit) *> I(fin)[x := o].void)`. -/
def gcFinalizer (node : Nat) (env : List Val) (oc : Val) : IO :=
  .flatMap (ocValTerm node oc) (clo node .gcFinK env)

/-- `io.reportError` (`IO.scala:967-971`): `io.handleErrorWith(t => …)`. -/
def reportErrorTerm (node : Nat) (io : IO) : IO :=
  .handleErrorWith io (clo node .reportK [])

/-- `IO.never` (`IO.scala:1560`, `IO.scala:2198`, `kernel/.../Async.scala:168`):
`IO.async(_ => IO.pure(Some(IO.unit)))`, which is `IOCont(body)` (`IO.scala:1418-1431`). -/
def neverTerm (node : Nat) : IO := .ioCont (clo node .neverBody [])

/-- A translation error as a thrown error. -/
def TrErr.toErr : TrErr → Err
  | .typeError => typeErr
  | .unsupported _ => harnessErr
  | .userThrow e => e

/-- The inverse of `TrErr.toErr` for an error of a build-time call (a `Bind` function of a
resource term): `TypeError`, the harness error, or a user error (`rThrow`). -/
def TrErr.ofErr (e : Err) : TrErr :=
  if e == typeErr then .typeError else if e == harnessErr then .unsupported "harness" else .userThrow e

/-- The two source codes of a v2 combinator at `node` (`raceSrcA`, `raceSrcB`, with the
snapshot); `Env.srcIO` rebuilds `I(a)` and `I(b)` from them. -/
def combSrcs (node : Nat) (env : List Val) (vw : View) : Val × Val :=
  (.nat (Clo.encode { node, lam := .raceSrcA, vals := snapVal vw :: env }),
   .nat (Clo.encode { node, lam := .raceSrcB, vals := snapVal vw :: env }))

mutual
/-- `I(p)` with `p` at pre-order number `node`, in environment `env`. `vw` is the state that
Scala reads when it builds the term (see "State read at construction"). `R` gives the meaning
of the resource codes (`renvOf`). -/
def tr (R : Resource.REnv) : Prog → (node : Nat) → (env : List Val) → (vw : View) → Except TrErr IO
  | .pure a, _, env, _ => do pure (.pure (← atomVal env a))
  | .raise c, _, _, _ => pure (.error (userErr c))
  | .delay _ _, node, env, _ => pure (.delay (clo node .delayThunk env))
  | .bind e _, node, env, vw => do pure (.flatMap (← tr R e (node + 1) env vw) (clo node .bindK env))
  | .seq e _, node, env, vw => do pure (.flatMap (← tr R e (node + 1) env vw) (clo node .seqK env))
  | .map e _, node, env, vw => do pure (.map (← tr R e (node + 1) env vw) (clo node .mapFn env))
  | .handleErrorWith e _, node, env, vw => do
    pure (.handleErrorWith (← tr R e (node + 1) env vw) (clo node .hewK env))
  | .attempt e, node, env, vw => do
    pure (.map (.attempt (← tr R e (node + 1) env vw)) (clo node .attemptMap env))
  | .uncancelable _, node, env, _ => pure (.uncancelable (clo node .uncBody env))
  | .poll q e, node, env, vw =>
    -- `env(q) match { case Bound.P(poll) => poll(run(e, env)); case _ => raiseError }`;
    -- `poll(ioa) = UnmaskRunLoop(ioa, id, self)` (`IOFiber.scala:564-567`).
    match env[q]? with
    | some (.poll m f) => do pure (pollTerm (← tr R e (node + 1) env vw) m f)
    | _ => pure (.error typeErr)
  | .onCancel e fin _, node, env, vw => do
    -- `run(e).onCancel(IO.delay(emit) *> run(fin).void)`; `*>` = `flatMap(_ => that)`
    -- (`IO.scala:138-139`, `IO.scala:903-904`); `onCancel` = `OnCancel` (`IO.scala:590-591`).
    -- `run(fin)` is built now: `ocFinThen` captures the snapshot.
    let ie ← tr R e (node + 1) env vw
    let _ ← tr R fin (node + 1 + e.size) env vw
    pure (.onCancel ie (.flatMap (.delay (clo node .ocFinEmit env))
      (clo node .ocFinThen (snapVal vw :: env))))
  | .guaranteeCase e _ _, node, env, vw => do
    -- `IO.guaranteeCase` = `IO.uncancelable { poll => … }` (`IO.scala:523-530`). `run(e)` is
    -- built now: `gcBody` captures the snapshot.
    let _ ← tr R e (node + 1) env vw
    pure (.uncancelable (clo node .gcBody (snapVal vw :: env)))
  | .canceled, node, _, _ => pure (.map .canceled (clo node .asUnit []))
  | .cede, node, _, _ => pure (.map .cede (clo node .asUnit []))
  | .never, node, _, _ => pure (neverTerm node)
  | .start e, node, env, vw => do
    pure (.map (.start (← tr R e (node + 1) env vw)) (clo node .fiberHandle []))
  | .join f, node, env, vw => do
    -- `fiberOf(⟦f⟧).join.flatMap(ocVal)`; `join` reads `_join` now (`IOFiber.scala:203-207`).
    match ← atomVal env f with
    | .fiber t => pure (.flatMap (IO.joinOf t (vw.outcome t)) (clo node .ocValK []))
    | w =>
      -- track V: a `Supervisor` restart wrapper; `def join = resultR.get` (`Supervisor.scala:281`)
      match CatsEffectInLean.Std.Supervisor.wrapOf? w with
      | some r => pure (.flatMap (IO.deferredGetOf r.res (vw.deferred r.res)) (clo node .ocValK []))
      | none => throw .typeError
  | .cancel f, node, env, vw => do
    -- `fiberOf(⟦f⟧).cancel.as(VUnit)`; `cancel` reads `_cancel` now (`IOFiber.scala:197-201`);
    -- `as` = `map(_ => b)` (`IO.scala:182-183`).
    match ← atomVal env f with
    | .fiber t => pure (.map (IO.cancelOf t (vw.outcome t)) (clo node .asUnit []))
    | w =>
      -- track V: the wrapper's `val cancel` (`Supervisor.scala:235-279`)
      match CatsEffectInLean.Std.Supervisor.wrapOf? w with
      | some r => pure (.map (CatsEffectInLean.Std.Supervisor.wCancelIO r.toW) (clo node .asUnit []))
      | none => throw .typeError
  | .racePair a b, node, env, vw => do
    let ia ← tr R a (node + 1) env vw
    let ib ← tr R b (node + 1 + a.size) env vw
    pure (.flatMap (.racePair ia ib) (clo node .rpK []))
  | .sleep ms, node, _, _ =>
    -- `IO.sleep(fd)` = `Sleep(fd)` (`IO.scala:1692-1696`), then `.as(VUnit)`.
    pure (.map (.sleep ms) (clo node .asUnit []))
  | .refNew v, node, env, _ => do
    -- `IO.ref(v).map(r => VRef(h.newRef(r)))`; `IO.ref(a) = IO(Ref.unsafe(a))` (`IO.scala:1822`);
    -- `IO(a) = delay(a)` (`IO.scala:1275`).
    let _ ← atomVal env v
    pure (.map (.delay (clo node .refNewThunk env)) (clo node .refHandle []))
  | .refGet r, node, env, _ => do
    let _ ← refId env r
    pure (.delay (clo node .refGetThunk env))
  | .refSet r v, node, env, _ => do
    let _ ← refId env r
    let _ ← atomVal env v
    pure (.flatMap (.delay (clo node .refSetThunk env)) (clo node .refSetThen env))
  | .refModify r _, node, env, _ => do
    let _ ← refId env r
    pure (.delay (clo node .refModifyThunk env))
  | .deferredNew, node, _, _ =>
    -- `IO.deferred[Val].map(d => VDeferred(h.newDeferred(d)))`;
    -- `IO.deferred = IO(new IODeferred[A])` (`IO.scala:1824`).
    pure (.map (.delay (clo node .deferredNewThunk [])) (clo node .deferredHandle []))
  | .deferredGet d, _, env, vw => do
    -- `deferredOf(⟦d⟧).get` reads `cell` now (`IODeferred.scala:71`).
    let .deferred i ← atomVal env d | throw .typeError
    pure (IO.deferredGetOf i (vw.deferred i))
  | .deferredComplete d v, node, env, _ => do
    -- `dfd.complete(v).flatMap(ok => IO.delay { emit complete; VBool(ok) })`;
    -- `complete(a) = IO { … }` (`IODeferred.scala:62-69`).
    let .deferred i ← atomVal env d | throw .typeError
    let x ← atomVal env v
    pure (.flatMap (.delay (.rt (.deferredComplete i x))) (clo node .dcThen env))
  | .async _ _, node, env, _ | .asyncFin _ _ _, node, env, _ =>
    -- `IO.executionContext.flatMap { ec => IO.async[Val] { cb => IO.delay { … } } }`.
    pure (.flatMap .readEC (clo node .asyncEc env))
  | .case on lk rk, node, env, vw => do
    match ← atomVal env on with
    | .left v => tr R lk (node + 1) (v :: env) vw
    | .right v => tr R rk (node + 1 + lk.size) (v :: env) vw
    | _ => pure (.error typeErr)
  | .split on k, node, env, vw => do
    match ← atomVal env on with
    | .pair x y => tr R k (node + 1) (y :: x :: env) vw
    | _ => pure (.error typeErr)
  -- format v1
  | .syncStep _ _, _, _, _ => throw .typeError -- below the root: the decoder prevents this
  | .timeout e ms, node, env, vw => do
    -- `I(e).timeout(ms.millis)` (`IO.scala:818-823`, `IO.scala:850-860`) = `Timeout.timeoutIO`.
    -- Scala builds `I(e)` now; the model builds it in the `body` closure from `src`, with the
    -- snapshot.
    let _ ← tr R e (node + 1) env vw
    pure (Timeout.timeoutIO (.nat (Clo.encode { node, lam := .timeoutSrc, vals := snapVal vw :: env })) ms)
  | .timeoutTo e fb ms, node, env, vw => do
    -- `I(e).timeoutTo(ms.millis, I(fb))` (`IO.scala:850-860`) = `Timeout.timeoutToIO`. Scala
    -- builds `I(e)`, then `I(fb)`, now; the model builds them in closures from the codes, with
    -- the snapshot.
    let _ ← tr R e (node + 1) env vw
    let _ ← tr R fb (node + 1 + e.size) env vw
    let code (lam : Lam) : Val := .nat (Clo.encode { node, lam, vals := snapVal vw :: env })
    pure (Timeout.timeoutToIO (code .timeoutSrc) (code .timeoutFb) ms)
  | .queueNew, node, _, _ =>
    -- `Queue.unbounded[IO, Val].map(q => VQueue(h.newQueue(q)))` (`Queue.scala:160-167`)
    pure (.map CatsEffectInLean.Std.Queue.newIO (clo node .queueHandle []))
  | .queueOffer q v, node, env, _ => do
    -- `queueOf(⟦q⟧).offer(⟦v⟧).as(VUnit)`
    let b ← queueId env q
    let x ← atomVal env v
    pure (.map (CatsEffectInLean.Std.Queue.offerIO b x) (clo node .asUnit []))
  | .queueTake q, _, env, _ => do
    -- `queueOf(⟦q⟧).take`
    pure (CatsEffectInLean.Std.Queue.takeIO (← queueId env q))
  | .queueTryTake q, node, env, _ => do
    -- `queueOf(⟦q⟧).tryTake.map { case Some(v) => VRight(v); case None => VLeft(VUnit) }`
    pure (.map (CatsEffectInLean.Std.Queue.tryTakeIO (← queueId env q)) (clo node .optEither []))
  | .allocatedCase r, node, env, _ => do
    -- `I_R(r).allocatedCase.map(_._1)`; `allocatedCase` runs `loop` now (`Resource.scala:464-531`)
    let res ← trRes R r (node + 1) env
    match Resource.allocatedCase R res with
    | .ok io => pure (.map io (clo node .allocFst []))
    | .error e => throw (TrErr.ofErr e)
  | .rPure _, _, _, _ | .rEval _, _, _, _ | .rMake _ _, _, _, _ | .rFlatMap _ _, _, _, _
  | .rBoth _ _, _, _, _ | .rThrow _, _, _, _ | .rGuaranteeCase _ _ _, _, _, _ =>
    throw .typeError -- a resource node at an `IO` position: the decoder prevents this
  -- format v2 (track Res): `I_R(r).use(x => I(k))` = `r.fold(f, _.apply(_))`
  -- (`Resource.scala:207-208`, mirror `Model/ResourceUse.lean`). `fold` runs `loop` now; a `Pure`
  -- at the end calls `f` now (`I(k)` with the current view).
  | .rUse r k, node, env, vw => do
    let res ← trRes R r (node + 1) env
    let out (a : Val) : List UserEffect × Except Err IO :=
      match tr R k (node + 1 + r.size) (a :: env) vw with
      | .ok io => ([], .ok io)
      | .error e => ([], .error e.toErr)
    match (ResourceUse.foldLoop R.bind out (ResourceUse.OnOut.user (cloId node .ruUse env)).toVal
        ResourceUse.OnRel.apply.toVal Resource.loopFuel res []).2 with
    | .ok io => pure io
    | .error e => throw (TrErr.ofErr e)
  -- format v2 (batch 6.3): `IO.parTraverseN(n)(xs)(x => I(f)).map(list)` (`IO.scala:1593-1594`,
  -- mirror `Model/ParTraverse.lean`); the atoms are read now
  | .parTraverseN k xs _, node, env, _ => do
    let vs ← xs.mapM (atomVal env)
    pure (.map (ParTraverse.parTraverseNIO k vs (cloId node .ptF env)) (clo node .ptList []))
  -- format v2 (Phase 7, track Q): the queue factories and ops (`Std/QueueFactory.lean`)
  | .qNew i cap, node, _, _ =>
    pure (.map (CatsEffectInLean.Std.QueueFactory.newIO (qKindOf i cap)) (clo node .qHandle []))
  | .qOffer q v, node, env, _ => do
    let o ← queueObj env q
    pure (.map (CatsEffectInLean.Std.QueueFactory.offerIO o (← atomVal env v)) (clo node .asUnit []))
  | .qTryOffer q v, node, env, _ => do
    let o ← queueObj env q
    pure (.map (CatsEffectInLean.Std.QueueFactory.tryOfferIO o (← atomVal env v)) (clo node .qBool []))
  | .qTake q, _, env, _ => do pure (CatsEffectInLean.Std.QueueFactory.takeIO (← queueObj env q))
  | .qTryTake q, node, env, _ => do
    pure (.map (CatsEffectInLean.Std.QueueFactory.tryTakeIO (← queueObj env q)) (clo node .optEither []))
  | .qTryTakeN q k, node, env, _ => do
    pure (.map (CatsEffectInLean.Std.QueueFactory.tryTakeNIO (← queueObj env q) k) (clo node .ptList []))
  | .qSize q, node, env, _ => do
    pure (.map (CatsEffectInLean.Std.QueueFactory.sizeIO (← queueObj env q)) (clo node .qNat []))
  -- format v2 (Phase 7, track D): `Std/Dequeue.lean`, `Std/PQueue.lean`
  | .dqNew cap unb, node, _, _ =>
    pure (.map (if unb then CatsEffectInLean.Std.Dequeue.newUnboundedIO else CatsEffectInLean.Std.Dequeue.newIO cap)
      (clo node .dqHandle []))
  | .dqOp i q v, node, env, _ => do
    let o ← dqObj env q
    let d ← dqOpOf i (← atomVal env v)
    let io := CatsEffectInLean.Std.Dequeue.opIO o d
    pure (match dqConv i with | some l => .map io (clo node l []) | none => io)
  | .pqNew cap unb, node, _, _ =>
    pure (.map (if unb then CatsEffectInLean.Std.PQueue.newUnboundedIO else CatsEffectInLean.Std.PQueue.newIO cap)
      (clo node .dqHandle []))
  | .pqOp i q v, node, env, _ => do
    let o ← pqObj env q
    let d ← pqOpOf i (← atomVal env v)
    let io := CatsEffectInLean.Std.PQueue.opIO o d
    pure (match pqConv i with | some l => .map io (clo node l []) | none => io)
  -- `I_R(r).allocated.flatMap { case (x, rel) => I(k).flatMap(b => rel.as(b)) }`
  -- (`Resource.scala:550-552`); `I_R(r)` is the code `ruRes` (`UEnv.resOf`)
  | .rAllocated r _, node, env, _ => do
    let _ ← trRes R r (node + 1) env
    pure (.flatMap (ResourceUse.allocatedIO (.nat (Clo.encode { node, lam := .ruRes, vals := env })))
      (clo node .raK env))
  -- format v2: `I(a).<op>(I(b))` (`IO.scala:638`, `:641`, `:243`, `:228`) = the kernel default
  -- with `IOAsync` (`Model/Race.lean`). Scala builds `I(a)` then `I(b)` now; the model builds them
  -- in the `body` closure from the source codes `raceSrcA`/`raceSrcB`, with the snapshot.
  | .race a b, node, env, vw => do
    let _ ← tr R a (node + 1) env vw
    let _ ← tr R b (node + 1 + a.size) env vw
    let (sa, sb) := combSrcs node env vw
    -- `.map { case Left(v) => VLeft(v); case Right(v) => VRight(v) }`
    pure (.map (Race.raceIO sa sb) (clo node .raceK []))
  | .raceOutcome a b, node, env, vw => do
    let _ ← tr R a (node + 1) env vw
    let _ ← tr R b (node + 1 + a.size) env vw
    let (sa, sb) := combSrcs node env vw
    -- `.flatMap { case Left(oc) => ocVal(oc).map(VLeft(_)); case Right(oc) => ... }`
    pure (.flatMap (Race.raceOutcomeIO sa sb) (clo node .roK []))
  | .both a b, node, env, vw => do
    let _ ← tr R a (node + 1) env vw
    let _ ← tr R b (node + 1 + a.size) env vw
    let (sa, sb) := combSrcs node env vw
    -- `.map { case (x, y) => VPair(x, y) }`
    pure (.map (Race.bothIO sa sb) (clo node .pairK []))
  | .bothOutcome a b, node, env, vw => do
    let _ ← tr R a (node + 1) env vw
    let _ ← tr R b (node + 1 + a.size) env vw
    let (sa, sb) := combSrcs node env vw
    -- `.flatMap { case (oa, ob) => ocVal(oa).flatMap(x => ocVal(ob).map(y => VPair(x, y))) }`
    pure (.flatMap (Race.bothOutcomeIO sa sb) (clo node .boK []))
  -- format v2: the mirror `Model/Bracket.lean`
  | .guarantee e fin _, node, env, vw => do
    -- `run(e).guarantee(IO.delay(emit) *> run(fin).void)` (`IO.scala:496-501`): both built now;
    -- the source codes capture the snapshot (`Env.bracketSrcIO` rebuilds them)
    let _ ← tr R e (node + 1) env vw
    let _ ← tr R fin (node + 1 + e.size) env vw
    let sv := snapVal vw :: env
    pure (Bracket.guaranteeIO (.ext (.nat (Clo.encode { node, lam := .gSrcE, vals := sv })))
      (.ext (.nat (Clo.encode { node, lam := .gSrcFin, vals := sv }))))
  | .bracket acq _ _ _, node, env, vw => do
    -- `run(acq).bracket(use)(release)` (`IO.scala:338-339`); `run(acq)` is built now
    let _ ← tr R acq (node + 1) env vw
    pure (Bracket.bracketIO (.ext (.nat (Clo.encode { node, lam := .brAcqSrc, vals := snapVal vw :: env })))
      (cloId node .brUse env) (cloId node .brRel env))
  | .bracketCase acq _ _ _, node, env, vw => do
    -- `run(acq).bracketCase(use)(release)` (`IO.scala:370-371`)
    let _ ← tr R acq (node + 1) env vw
    pure (Bracket.bracketCaseIO (.ext (.nat (Clo.encode { node, lam := .brAcqSrc, vals := snapVal vw :: env })))
      (cloId node .brUse env) (cloId node .brcRel env))
  | .bracketFull _ _ _ _, node, env, _ =>
    -- `IO.bracketFull(acquire)(use)(release)` (`IO.scala:1826-1830`)
    pure (Bracket.bracketFullIO (cloId node .bfAcq env) (cloId node .brUse env) (cloId node .brcRel env))
  -- format v2 (track M): the mirror `Model/Memoize.lean`
  | .memoize e, node, env, vw => do
    -- `run(e).memoize.map(get => VMemo(h.newMemo(get)))` (`IO.scala:944-945`): `run(e)` is built
    -- now; the source code captures the snapshot (`Env.srcIO` rebuilds it)
    let _ ← tr R e (node + 1) env vw
    pure (.map (Memoize.memoizeIO (.nat (Clo.encode { node, lam := .memoSrc, vals := snapVal vw :: env })))
      (clo node .memoHandle []))
  | .memoGet m, _, env, _ => do
    -- `memoOf(⟦m⟧)`: the `get` itself
    match Memoize.getOfVal? (← atomVal env m) with
    | some io => pure io
    | none => throw .typeError
  -- format v2 (Phase 7, track S): the mirrors `Model/Semaphore.lean`, `Model/Mutex.lean`
  | .semNew k, node, _, _ =>
    -- `Semaphore[IO](n).map(s => VSem(h.newSem(s)))` (`Semaphore.scala:130-133`)
    pure (.map (Semaphore.newIO k) (clo node .semHandle []))
  | .semAcquireN s k, node, env, _ => do
    pure (.map (Semaphore.acquireNIO (← semObj env s) k) (clo node .asUnit []))
  | .semReleaseN s k, node, env, _ => do
    pure (.map (Semaphore.releaseNIO (← semObj env s) k) (clo node .asUnit []))
  | .semTryAcquireN s k, node, env, _ => do
    pure (.map (Semaphore.tryAcquireNIO (← semObj env s) k) (clo node .semVal []))
  | .semAvailable s, node, env, _ => do
    pure (.map (Semaphore.availableIO (← semObj env s)) (clo node .semVal []))
  | .semCount s, node, env, _ => do
    pure (.map (Semaphore.countIO (← semObj env s)) (clo node .semCountMap []))
  | .semPermit s _, node, env, _ => do
    -- `semOf(⟦s⟧).permit.use(_ => I(e))`; `I(e)` is built when `use` calls the function
    pure (Semaphore.permitUseIO (← semObj env s) (cloId node .semUse env))
  | .mutexNew, node, _, _ =>
    -- `Mutex[IO].map(m => VMutex(h.newMutex(m)))` (`Mutex.scala:68-74`)
    pure (.map Mutex.newIO (clo node .mutexHandle []))
  | .mutexLock m _, node, env, _ => do
    pure (Mutex.lockUseIO (← mutexObj env m) (cloId node .mutexUse env))
  -- format v2 (Phase 7, track L): the mirrors `Std/CountDownLatch.lean`, `Std/CyclicBarrier.lean`
  | .cdlNew n, node, _, _ =>
    -- `CountDownLatch[IO](n).map(l => VLatch(h.newLatch(l)))` (`CountDownLatch.scala:57-65`);
    -- the decoder accepts only `n ≥ 1`
    match CatsEffectInLean.Std.CountDownLatch.apply? n with
    | some io => pure (.map io (clo node .latchHandle []))
    | none => throw .typeError
  | .cdlRelease l, node, env, _ => do
    -- `latchOf(⟦l⟧).release.as(VUnit)`; `as` = `map(_ => b)` (`IO.scala:182-183`)
    match CatsEffectInLean.Std.CountDownLatch.latchOf? (← atomVal env l) with
    | some (r, v) => pure (.map (CatsEffectInLean.Std.CountDownLatch.releaseIO r v) (clo node .asUnit []))
    | none => throw .typeError
  | .cdlAwait l, node, env, _ => do
    -- `latchOf(⟦l⟧).await.as(VUnit)`
    match CatsEffectInLean.Std.CountDownLatch.latchOf? (← atomVal env l) with
    | some (r, _) => pure (.map (CatsEffectInLean.Std.CountDownLatch.awaitIO r) (clo node .asUnit []))
    | none => throw .typeError
  -- format v2 (Phase 7, track V): the mirror `Std/Supervisor.lean`
  | .supUse aw rs cv _, node, env, _ =>
    -- `SupervisorShim(aw, rs, cv).use(s => run(k, env + (x -> VSup(h.newSup(s)))))`: the `use`
    -- function builds `I(k)` when it is called
    let rsV : Val := if rs then .some (.fn (cloId node .alwaysTrue [])) else .none
    pure (CatsEffectInLean.Std.Supervisor.useIO aw rsV (if cv then 1 else 0) 0 (cloId node .supUseK env))
  | .supervise s e, node, env, vw => do
    -- `supOf(⟦s⟧).supervise(run(e, env)).map(f => VFiber(h.fiberHandle(f)))`: `run(e, env)` is
    -- built now; the source code captures the snapshot (`Env.srcIO` rebuilds it)
    let _ ← tr R e (node + 1) env vw
    match CatsEffectInLean.Std.Supervisor.supOf? (← atomVal env s) with
    | some sp =>
      pure (.map (CatsEffectInLean.Std.Supervisor.superviseIO sp
        (.nat (Clo.encode { node, lam := .supSrc, vals := snapVal vw :: env }))) (clo node .supFiberHandle []))
    | none => throw .typeError
  -- format v2 (Phase 7, track P7D): the mirror `Std/Dispatcher.lean`; one worker (`Cpus = 1`)
  | .dUse par aw _, node, env, _ =>
    -- `(if par Dispatcher.parallel[IO](aw) else Dispatcher.sequential[IO](aw)).use(d => run(k, ...))`
    pure (CatsEffectInLean.Std.Dispatcher.useIO' par aw 1 0 (cloId node .dUseK env))
  | .dSubmit d e, node, env, vw => do
    -- `val fa = run(e, env)` is built now (the source captures the snapshot);
    -- `IO(dispOf(d).unsafeToFutureCancelable(fa)).map(p => VFut(h.newFut(p)))`
    let _ ← tr R e (node + 1) env vw
    match CatsEffectInLean.Std.Dispatcher.dispOf? (← atomVal env d) with
    | some dc =>
      pure (.map (CatsEffectInLean.Std.Dispatcher.submitIO dc
        (.nat (Clo.encode { node, lam := .dSrc, vals := snapVal vw :: env })) false) (clo node .dFutHandle []))
    | none => throw .typeError
  | .dForget d e, node, env, vw => do
    -- `val fa = run(e, env)`; `IO(dispOf(d).unsafeRunAndForget(fa)).as(VUnit)`
    let _ ← tr R e (node + 1) env vw
    match CatsEffectInLean.Std.Dispatcher.dispOf? (← atomVal env d) with
    | some dc =>
      pure (.map (CatsEffectInLean.Std.Dispatcher.submitIO dc
        (.nat (Clo.encode { node, lam := .dSrc, vals := snapVal vw :: env })) true) (clo node .asUnit []))
    | none => throw .typeError
  | .dCancel f, node, env, _ => do
    -- `IO(futOf(f)._2()).map(c => VFut(h.newFut((c, null))))`
    match ← atomVal env f with
    | .pair (.ref _) c =>
      match CatsEffectInLean.Std.Dispatcher.cancelOf? c with
      | some (dc, st) => pure (.map (CatsEffectInLean.Std.Dispatcher.cancelIO dc st) (clo node .dFutHandle []))
      | none => throw .typeError
    | _ => throw .typeError
  | .dPoll f, node, env, _ => do
    -- `IO(futOf(f)._1.value).map(pollVal)`
    match ← atomVal env f with
    | .pair (.ref r) _ => pure (.map (.delay (clo node .dPollThunk [.ref r])) (clo node .dPollVal []))
    | _ => throw .typeError
  -- format v2 (Phase 7, track H): the mirror `Std/Hotswap.lean`. `I_R(res)` is the code `hsRes`
  -- (`UEnv.resOf`). The `use` function of kind 1 binds `pair (nat 1) h` (the static type
  -- `NonEmptyHotswap[IO, Option[Val]]`; programs never print a hotswap handle).
  | .hsUse kind r _, node, env, _ => do
    if kind == 0 || kind == 3 then do let _ ← trRes R r (node + 1) env
    pure (CatsEffectInLean.Std.Hotswap.useIO kind 0 (.nat (Clo.encode { node, lam := .hsRes, vals := env }))
      (cloId node .hsUseK env))
  | .hsSwap h r, node, env, _ => do
    let _ ← trRes R r (node + 1) env
    let code : Val := .nat (Clo.encode { node, lam := .hsRes, vals := env })
    match hsAtom? (← atomVal env h) with
    -- `Hotswap#swap` returns `R`
    | some (_, true, s, st, v) => pure (CatsEffectInLean.Std.Hotswap.hswapIO s st code v)
    -- kind 1: `swap(I_R(res).map(Some(_))).as(VUnit)`
    | some (true, false, s, st, v) =>
      pure (.map (CatsEffectInLean.Std.Hotswap.swapIO s st (CatsEffectInLean.Std.Hotswap.someRes code) v)
        (clo node .asUnit []))
    | some (false, false, s, st, v) =>
      pure (.map (CatsEffectInLean.Std.Hotswap.swapIO s st code v) (clo node .asUnit []))
    | none => throw .typeError
  | .hsGet h _, node, env, _ => do
    match hsAtom? (← atomVal env h) with
    | some (opt, isH, s, st, v) =>
      if opt || isH then pure (CatsEffectInLean.Std.Hotswap.getOptUseIO s st (cloId node .hsGetK env) v)
      else pure (CatsEffectInLean.Std.Hotswap.getUseIO s st (cloId node .hsGetK env) v)
    | none => throw .typeError
  | .hsClear h, node, env, _ => do
    match hsAtom? (← atomVal env h) with
    | some (opt, isH, s, st, v) =>
      if opt || isH then pure (.map (CatsEffectInLean.Std.Hotswap.clearIO s st v) (clo node .asUnit []))
      else throw .typeError
    | none => throw .typeError
  | .cbNew n, node, _, _ =>
    -- `CyclicBarrier[IO](n).map(b => VBarrier(h.newBarrier(b)))` (`CyclicBarrier.scala:58-91`)
    match CatsEffectInLean.Std.CyclicBarrier.apply? n with
    | some io => pure (.map io (clo node .barrierHandle []))
    | none => throw .typeError
  | .cbAwait b, node, env, _ => do
    -- `barrierOf(⟦b⟧).await.as(VUnit)` (the `val await` of `CyclicBarrier.scala:67`)
    match CatsEffectInLean.Std.CyclicBarrier.barrierOf? (← atomVal env b) with
    | some (r, cap, v) => pure (.map (CatsEffectInLean.Std.CyclicBarrier.awaitIO r cap v) (clo node .asUnit []))
    | none => throw .typeError
  -- format v2 (Phase 7, track A): the mirror `Std/AtomicCell.lean`
  | .acOf k v, node, env, _ => do
    -- `AtomicCell[IO].of(v)` / `AtomicCell.concurrent[IO, Val](v)`, then `.map(c => VCell(h.newCell(c)))`
    pure (.map (CatsEffectInLean.Std.AtomicCell.ofIO k (← atomVal env v)) (clo node .acCellHandle []))
  | .acEmpty, node, _, _ =>
    -- `AtomicCell[IO].empty[Val](using valZero, IO.asyncForIO)` (`AtomicCell.scala:148-149`)
    pure (.map (CatsEffectInLean.Std.AtomicCell.emptyIO 0 (.nat 0)) (clo node .acCellHandle []))
  | .acGet c, _, env, _ => do
    pure (CatsEffectInLean.Std.AtomicCell.opIO 0 (← cellObj env c) .unit)
  | .acVal i c v, node, env, _ => do
    -- `set(v).as(VUnit)` (`as` = `map(_ => b)`, `IO.scala:182-183`) or `getAndSet(v)`
    let io := CatsEffectInLean.Std.AtomicCell.opIO i (← cellObj env c) (← atomVal env v)
    pure (if i == 1 then .map io (clo node .asUnit []) else io)
  | .acFn i c _, node, env, _ => do
    -- `cell.<op>(s => call(fn, s))`; `update` then `.as(VUnit)`
    -- the function needs no environment (`fn` is in the node): a small closure code
    let io := CatsEffectInLean.Std.AtomicCell.opIO i (← cellObj env c) (.fn (cloId node .acPureFn []))
    pure (if i == 4 then .map io (clo node .asUnit []) else io)
  | .acEval i c _, node, env, _ => do
    -- `cell.<op>(s => run(e, env + (x -> s)))`; `evalUpdate` then `.as(VUnit)`
    let io := CatsEffectInLean.Std.AtomicCell.opIO i (← cellObj env c) (.fn (cloId node .acEvalFn env))
    pure (if i == 5 then .map io (clo node .asUnit []) else io)
  -- format v2 (Phase 7, track M): the mirror `Std/MapRef.lean`; every op ends with `.map(conv)`
  | .mrNew f n init, node, env, _ => do
    -- `Map.from(init)` (distinct keys), then the factory, then `.map(m => VMapRef(h.newMapRef(m)))`
    let es ← init.mapM fun (kk, a) => do pure (Val.pair (.nat kk) (← atomVal env a))
    pure (.map (CatsEffectInLean.Std.MapRef.factoryIO f n es) (clo node .mrHandle []))
  | .mrVal i m k d v, node, env, _ => do
    let mo ← mapRefObj env m
    let kk ← mrKey env k
    let dv ← mrDflt env d
    let x ← atomVal env v
    -- `set(valOpt(v))`, `getAndSet(valOpt(v))` of an `Option` ref: `valOpt` runs when Scala builds the term
    let arg ← if d.isNone && (i == 1 || i == 2) then mrValOpt x else pure x
    pure (.map (CatsEffectInLean.Std.MapRef.opIO i mo kk dv arg) (clo node .mrOut []))
  | .mrFn i m k d _, node, env, _ => do
    let mo ← mapRefObj env m
    let kk ← mrKey env k
    let dv ← mrDflt env d
    -- the function needs no environment (`fn` is in the node)
    let io := CatsEffectInLean.Std.MapRef.opIO i mo kk dv (.fn (cloId node .mrUserFn []))
    pure (.map io (clo node .mrOut []))
  | .mrAccess m k d _, node, env, _ => do
    let mo ← mapRefObj env m
    let kk ← mrKey env k
    let dv ← mrDflt env d
    pure (.flatMap (CatsEffectInLean.Std.MapRef.opIO 7 mo kk dv .unit) (clo node .mrAccK env))
  -- format v2 (Phase 8, track N4): the mirror `Model/IOLocal.lean`
  | .localNew v, node, env, _ => do
    -- `IOLocal(⟦v⟧).map(l => VLocal(h.newLocal(l)))` (`IOLocal.scala:285`)
    pure (.map (CatsEffectInLean.Model.IOLocal.applyIO (← atomVal env v)) (clo node .localHandle []))
  | .localOp i l v _, node, env, _ => do
    let (r, d) ← localObj env l
    -- `update`/`modify`: the function `s => call(fn, s)` needs no environment (`fn` is in the node)
    let x ← if i == 3 || i == 4 then pure (Val.fn (cloId node .localPureFn [])) else atomVal env v
    let io := CatsEffectInLean.Model.IOLocal.opIO i r d x
    -- `set`, `reset`, `update`: `.as(VUnit)`
    pure (if i == 1 || i == 2 || i == 3 then .map io (clo node .asUnit []) else io)
  | .mrSetter s v, node, env, _ => do
    let (sid, opt) ← setterOf env s
    let x ← atomVal env v
    let x ← if opt then mrValOpt x else pure x
    pure (.map (.flatMap (.pure x) (.user sid)) (clo node .mrOut []))


/-- `I_R(r)`: the `Resource` term of a resource node (`Interp.scala` `res`). The `IO` programs
inside are built with an empty view (the resource restriction, `Prog.resViewFree`). -/
def trRes (R : Resource.REnv) : Prog → (node : Nat) → (env : List Val) → Except TrErr Resource.Res
  -- `Resource.pure(⟦a⟧)` (`Resource.scala:977-978`)
  | .rPure a, _, env => do pure (Resource.Res.pureOf (← atomVal env a))
  -- `Resource.eval(I(e))` (`Resource.scala:992-993`)
  | .rEval e, node, env => do pure (Resource.Res.evalOf (← tr R e (node + 1) env {}))
  -- `Resource.make(I(acq))(a => I(rel)[x := a].void)` (`Resource.scala:900-902`); `I(acq)` is
  -- built now, `I(rel)` when the release function runs
  | .rMake acq _, node, env => do
    let _ ← tr R acq (node + 1) env {}
    pure (Resource.Res.make (Clo.encode { node, lam := .resAcquire, vals := env })
      (Clo.encode { node, lam := .resRelease, vals := env }))
  -- `I_R(r).flatMap(v => I_R(k)[x := v])` (`Resource.scala:388-389`)
  | .rFlatMap r _, node, env => do
    pure (Resource.Res.flatMap (← trRes R r (node + 1) env) (Clo.encode { node, lam := .resBind, vals := env }))
  -- format v2 (track Res): `I_R(a).both(I_R(b)).map { case (x, y) => VPair(x, y) }`
  -- (`Resource.scala:286-314`, `:396-397`); the sides are the codes `rbA`, `rbB` (`UEnv.resOf`)
  | .rBoth a b, node, env => do
    let _ ← trRes R a (node + 1) env
    let _ ← trRes R b (node + 1 + a.size) env
    pure (Resource.Res.flatMap
      (ResourceUse.bothRes (.nat (Clo.encode { node, lam := .rbA, vals := env }))
        (.nat (Clo.encode { node, lam := .rbB, vals := env })))
      (Clo.encode { node, lam := .rbPair, vals := [] }))
  -- Phase 8, track N5: `throw UserError(c)` (`Interp.scala` `res`, `RThrow`)
  | .rThrow c, _, _ => throw (.userThrow (userErr c))
  -- Phase 8, track N6: `I_R(res).guaranteeCase(fin)` (`Resource.scala:593-608`, mirror
  -- `Model/ResourceGuarantee.lean`): `Resource.applyFull(...)` with the resource code `rgRes`
  -- (`UEnv.resOf`) and the `fin` code `rgFin` (`REnv.bind`); `I_R(res)` is built now
  | .rGuaranteeCase r _ _, node, env => do
    let _ ← trRes R r (node + 1) env
    pure (ResourceGuarantee.gcRes (.nat (Clo.encode { node, lam := .rgRes, vals := env }))
      (Clo.encode { node, lam := .rgFin, vals := env }))
  | _, _, _ => throw .typeError
end

/-! ## The meaning of the resource codes -/

/-- A user environment for `REnv.user`: the translation never makes `AllocFn.user` or
`RelFn.user`, so it is never called. -/
def harnessUser : UserEnv where
  call _ _ _ := { out := .throw harnessErr }

/-- The `REnv` codes of the program at level `R` (the level below), without the `Allocate`
functions of `rGuaranteeCase` (`rawEnv`). -/
def rawEnvBase (look : Nat → Option Prog) (R : Resource.REnv) : Resource.REnv :=
    { user := harnessUser
      -- `v => I_R(k)[x := v]` of `rFlatMap`; Phase 7, track H: `a => Resource.pure(Some(a))` of
      -- `next.map(_.some)` (`Hotswap#swap`, `HotswapShim`, `hsSwap` of kind 1)
      bind := CatsEffectInLean.Std.Hotswap.bindH fun k v =>
        match Clo.decode? k with
        | some { node, lam := .resBind, vals } =>
          match look node with
          | some (.rFlatMap r kk) =>
            match trRes R kk (node + 1 + r.size) (v :: vals) with
            | .ok res => .ok res
            | .error e => .error e.toErr
          | _ => .error harnessErr
        -- `{ case (x, y) => VPair(x, y) }` of `rBoth`'s `.map`: `a => Resource.pure(f(a))`
        | some { lam := .rbPair, .. } =>
          match v with
          | .pair x y => .ok (.pure (.pair x y))
          | _ => .error typeErr
        -- Phase 8, track N6: `fin` of `rGuaranteeCase`: `{ case Outcome.Succeeded(_) =>
        -- I_R(succ).map(_ => ()); case _ => I_R(other).map(_ => ()) }`; a throw of the branch
        -- (`rThrow`) is a throw of `fin`
        | some { node, lam := .rgFin, vals } =>
          match look node with
          | some (.rGuaranteeCase r u o) =>
            let branch := match v with
              | .ocSucceeded _ => trRes R u (node + 1 + r.size) vals
              | _ => trRes R o (node + 1 + r.size + u.size) vals
            match branch with
            | .ok res => .ok (.flatMap res (Clo.encode { node, lam := .rgVoid, vals := [] }))
            | .error e => .error e.toErr
          | _ => .error harnessErr
        -- `_ => ()` of `.map(_ => ())`: `a => Resource.pure(())`
        | some { lam := .rgVoid, .. } => .ok (.pure .unit)
        | _ => .error harnessErr
      -- `I(acq)` of `rMake`
      acquire := fun k =>
        match Clo.decode? k with
        | some { node, lam := .resAcquire, vals } =>
          match look node with
          | some (.rMake acq _) =>
            match tr R acq (node + 1) vals {} with
            | .ok io => io
            | .error e => .error e.toErr
          | _ => .error harnessErr
        | _ => .error harnessErr
      -- `a => I(rel)[x := a].void` of `rMake`; `void` = `map(_ => ())` (`IO.scala:961-962`)
      release := fun k a =>
        match Clo.decode? k with
        | some { node, lam := .resRelease, vals } =>
          match look node with
          | some (.rMake acq rel) =>
            match tr R rel (node + 1 + acq.size) (a :: vals) {} with
            | .ok io => .ok (.map io (clo node .voidFn []))
            | .error e => .error e.toErr
          | _ => .error harnessErr
        | _ => .error harnessErr }

/-- The `Res` codes of the program (track Res, `UEnv.resOf`): `I_R(res)` of `rUse`/`rAllocated`,
`I_R(a)`/`I_R(b)` of `rBoth`, built with the level below `R`. -/
def resOfR (look : Nat → Option Prog) (R : Resource.REnv) (c : Val) : Option Resource.Res :=
  let ok (x : Except TrErr Resource.Res) : Option Resource.Res := match x with
    | .ok r => some r
    | .error _ => none
  match c with
  | .nat k =>
    match Clo.decode? k with
    | some { node, lam := .ruRes, vals } =>
      match look node with
      | some (.rUse r _) | some (.rAllocated r _) => ok (trRes R r (node + 1) vals)
      | _ => none
    | some { node, lam := .rbA, vals } =>
      match look node with
      | some (.rBoth a _) => ok (trRes R a (node + 1) vals)
      | _ => none
    | some { node, lam := .rbB, vals } =>
      match look node with
      | some (.rBoth a b) => ok (trRes R b (node + 1 + a.size) vals)
      | _ => none
    -- Phase 8, track N6: `I_R(res)` of `rGuaranteeCase`
    | some { node, lam := .rgRes, vals } =>
      match look node with
      | some (.rGuaranteeCase r _ _) => ok (trRes R r (node + 1) vals)
      | _ => none
    -- Phase 7, track H: `I_R(res)` of `hsUse`/`hsSwap`
    | some { node, lam := .hsRes, vals } =>
      match look node with
      | some (.hsUse _ r _) | some (.hsSwap _ r) => ok (trRes R r (node + 1) vals)
      | _ => none
    | _ => none
  | _ => none

/-- The `REnv` codes of the program at level `R`: `rawEnvBase` with the `Allocate` functions of
`rGuaranteeCase` (`ResourceGuarantee.gUser`: the `Resource` interpreters call an `Allocate`
function through `REnv.user`). -/
def rawEnv (look : Nat → Option Prog) (R : Resource.REnv) : Resource.REnv :=
  let U : ResourceUse.UEnv :=
    { r := rawEnvBase look R, resOf := CatsEffectInLean.Std.Hotswap.resOfH (resOfR look R) }
  (ResourceGuarantee.gU U).r

/-- `REnv` with lookup `look` (pre-order node number → node of the root program). `fuel`
bounds the nesting of `allocatedCase` inside resource nodes. Each level is the program codes
(`rawEnv`) with the `Resource` use/allocated/both mirror (`ResourceUse.UEnv.rx`). -/
def renvF (look : Nat → Option Prog) : Nat → Resource.REnv
  | 0 =>
    { user := harnessUser, bind := fun _ _ => .error harnessErr, acquire := fun _ => .error harnessErr,
      release := fun _ _ => .error harnessErr }
  | n + 1 =>
    let R := renvF look n
    ResourceUse.UEnv.rx { r := rawEnv look R, resOf := CatsEffectInLean.Std.Hotswap.resOfH (resOfR look R) }

/-- The `UEnv` of root program `p` (track Res): `(uenvOf p).rx = renvOf p`. -/
def uenvOf (p : Prog) : ResourceUse.UEnv :=
  let R := renvF p.at? p.size
  { r := rawEnv p.at? R, resOf := CatsEffectInLean.Std.Hotswap.resOfH (resOfR p.at? R) }

/-- The `REnv` of root program `p`. -/
def renvOf (p : Prog) : Resource.REnv := renvF p.at? (p.size + 1)

end Difftest
