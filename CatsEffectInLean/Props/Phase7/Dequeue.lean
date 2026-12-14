import CatsEffectInLean.Std.PQueue
import CatsEffectInLean.Std.QueueFactory
import CatsEffectInLean.Model.Outcomes

/-!
# `Dequeue` and `PQueue`: sequential specifications, no lost element, no duplicate, FIFO, no deadlock, taker liveness, twin with `Queue`, CE-0120 (Phase 7, track D)

Models: `Std/Dequeue.lean` (`BoundedDequeue`, `BankersQueue`), `Std/PQueue.lean` (`PQueueImpl`,
`BinomialHeap`), and for the twin statement `Std/QueueFactory.lean` (track Q). `D` =
`std/shared/src/main/scala/cats/effect/std/Dequeue.scala`, `P` = `.../std/PQueue.scala`, at `v3.7.1`.

## The test harness (namespace 124)

The design of the track Q harness (`Props/Phase7/Queue.lean`): a dequeue or a priority queue never
calls user code except the `Order` of a priority queue (a parameter `le`). Its inputs are the elements
(data) and the method calls from fibers, which can be canceled at any point. So the statements
quantify over programs of the shape below, with all inputs as data, over all `PChoice` schedules
(`outcomesP`), and (for `PQueue`) over all orders `le`. No `WellFormed` hypothesis: the harness holds
no user code.

`rootIO t v scripts plan mode`:

1. `q <- factory(t)` with variant `v` (`v = 0`: Cats Effect v3.7.1).
2. One fiber per script. Each operation runs in the atomic pattern of the CE test suite
   (`IO.uncancelable(poll => poll(op).map(record))`, `QueueSuite.scala:793-850`; `DequeueSuite` and
   `PQueueSuite` share the queue tests). Events carry the script index. An `offer` also records
   `offerStart x` in the masked region before `poll(offer)`.
3. The plan: for each `(n, i)`, `IO.cede` `n` times, then `fiber_i.cancel`.
4. Mode `cancelAll`: cancel every fiber; mode `join js`: join the fibers in `js` (each outcome
   recorded), then cancel every fiber.
5. Drain: `tryTakeFront` (`tryTake` for a priority queue) until `None`, each element recorded as
   `drained x`.

Events (tag): 0 `offered x`, 1 `took x`, 2 `tryTook r`, 3 `tryOffered (x, b)`, 4 `drained x`,
5 `size n`, 6 `offerStart x`, 7 `joined (i, oc)`, 8 `reversed`, 9 `offeredN (l, rest)`
(`tryOffer*N(l)` returned `rest`), 10 `tookN l`.

## Statements

`Dequeue` (all capacities: `bounded(0)` is allowed, `D:271-272`; `unbounded` = `bounded(Int.MaxValue)`):

1. `seqSpec` (success claim, decision 63): one fiber, any script of the operations; trace and summary
   are those of a sequential double-ended queue with the capacity rule (Scaladoc `D:30-33`,
   `D:60-85`, `D:287-502`). `tryOfferFrontN` only with lists of at most one element (longer lists:
   statement 2).
2. `tryOfferFrontN.atFront`: `tryOfferFrontN(l)` puts every element of `l` at the front
   ("@param list the elements to be put at the front of the queue", `D:474-475`): after `offerBack`s
   of `xs` and `tryOfferFrontN(l)` with room for all, the drain gives a permutation of `l`, then
   `xs`. Refuted (CE-0120).
3. `noLoss`, 4. `noDup`, 5. `fifo` (the `Queue` interface methods: `offer` = `offerBack`, `take` =
   `takeFront`; Scaladoc of `Queue`, `Queue.scala:31-33`), 6. `noDeadlock`, 7. `takerLiveness`: as
   track Q, with all dequeue operations (`fifo`: the `Queue` methods only).
8. `queueTwin`: `Dequeue.bounded(cap)` and `Queue.boundedForConcurrent(cap)` (`cap >= 1`),
   `Dequeue.unbounded` and `Queue.unboundedForConcurrent`: the same results for one fiber and the
   `Queue` methods (`Dequeue extends Queue`, `D:27`).

`PQueue`:

9. `seqSpec`: one fiber, any script; with a lawful order on the offered elements, every `take`
   returns the least element ("A purely functional Priority Queue", `P:28-31`; the Scaladoc of
   `bounded`/`unbounded` and the `Queue` methods). Ties are equal values (a total order: `P:230-231`
   leaves the order of equal priorities undefined, so the statement needs antisymmetry).
10. `noLoss`, 11. `noDup`, 12. `noDeadlock`, 13. `takerLiveness`: for every `le` (the heap never
   drops or copies an element, whatever the order answers).

`Queue` (track Q mirror, review batch 20, C6):

14. `qNoLossTakeN`: `noLoss` of statement 3 for the `Queue` kinds, with `tryTakeN` in the scripts
   (default loop `QueueSource.scala:61-77`; atomic override `Queue.scala:700-737`). Refuted
   (CE-0121, `Queue.unbounded`).

Statement 8 has a variant parameter (`DqQueueTwinV v`, review batch 20, C3).
-/

namespace CatsEffectInLean.Props.Phase7.Dequeue

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Std
open CatsEffectInLean.Std.Dequeue (DOp)

/-- The harness namespace (track D: 120..129). -/
def hns : Nat := 124

/-! ## Targets and operations -/

/-- The structure under test. -/
inductive Tgt where
  /-- `Dequeue.bounded(cap)`. -/
  | dq (cap : Nat)
  /-- `Dequeue.unbounded`. -/
  | dqU
  /-- `PQueue.bounded(cap)`. -/
  | pq (cap : Nat)
  /-- `PQueue.unbounded`. -/
  | pqU
  /-- A track Q queue (the twin of statement 8). -/
  | q (k : QueueFactory.QKind)
  deriving DecidableEq, Repr

/-- The factory term with variant `v`. -/
def newIO (v : Nat) : Tgt → IO
  | .dq cap => CatsEffectInLean.Std.Dequeue.newIO cap v
  | .dqU => CatsEffectInLean.Std.Dequeue.newUnboundedIO v
  | .pq cap => PQueue.newIO cap v
  | .pqU => PQueue.newUnboundedIO v
  | .q k => QueueFactory.newIO k

/-- One operation of a script. -/
inductive Op where
  | op (d : DOp)
  | cede
  deriving DecidableEq, Repr

def Op.toVal : Op → Val
  | .op d => .some d.toVal
  | .cede => .none

def Op.ofVal? : Val → Option Op
  | .some d => (DOp.ofVal? d).map .op
  | .none => some .cede
  | _ => none

/-- The `PQueue` operation of a dequeue operation (the `Queue` methods only). -/
def toP : DOp → Option PQueue.POp
  | .offer false a => some (.offer a)
  | .tryOffer false a => some (.tryOffer a)
  | .take false => some .take
  | .tryTake false => some .tryTake
  | .size => some .size
  | .tryOfferN false l => some (.tryOfferN l)
  | .tryTakeN false n => some (.tryTakeN n)
  | _ => none

/-- A method that the object does not have (a type error of the caller). -/
def noMethod : IO := .error { code := 999999, kind := .fatal }

/-- The program of operation `d` on object `o` (by the family of `o`). -/
def opProg (o : Nat) (d : DOp) : IO :=
  if (CatsEffectInLean.Std.Dequeue.objOf? o).isSome then CatsEffectInLean.Std.Dequeue.opIO o d
  else if (PQueue.objOf? o).isSome then
    match toP d with
    | some p => PQueue.opIO o p
    | none => noMethod
  else if (QueueFactory.famOf o).isSome then
    match d with
    | .offer false a => QueueFactory.offerIO o a
    | .tryOffer false a => QueueFactory.tryOfferIO o a
    | .take false => QueueFactory.takeIO o
    | .tryTake false => QueueFactory.tryTakeIO o
    | .size => QueueFactory.sizeIO o
    | .tryTakeN false n => QueueFactory.tryTakeNIO o n
    | _ => noMethod
  else noMethod

/-- `tryTakeFront` / `tryTake` of the drain (the real method, no variant). -/
def drainTry (o : Nat) : IO :=
  if (CatsEffectInLean.Std.Dequeue.objOf? o).isSome then CatsEffectInLean.Std.Dequeue.tryTakeIO o false
  else if (PQueue.objOf? o).isSome then PQueue.tryTakeIO o
  else QueueFactory.tryTakeIO o

/-- The mode of the end of the root. -/
inductive Mode where
  | cancelAll
  | join (js : List Nat)
  deriving DecidableEq, Repr

def Mode.toVal : Mode → Val
  | .cancelAll => .none
  | .join js => .some (listV (js.map .nat))

def Mode.ofVal? : Val → Option Mode
  | .none => some .cancelAll
  | .some l => (unlistV l).bind fun xs => (xs.mapM fun | Val.nat n => some n | _ => none).map Mode.join
  | _ => none

/-- Event tags. -/
def evOffered : Nat := 0
def evTook : Nat := 1
def evTryTook : Nat := 2
def evTryOffered : Nat := 3
def evDrained : Nat := 4
def evSize : Nat := 5
def evOfferStart : Nat := 6
def evJoined : Nat := 7
def evReversed : Nat := 8
def evOfferedN : Nat := 9
def evTookN : Nat := 10

/-! ## Closures (namespace `hns`) -/

inductive DH where
  | afterNew (scripts plan mode : Val)
  | startNext (o : Nat) (fs rest plan mode : Val)
  | planCancel (o : Nat) (fs : Val) (i : Nat) (plan mode : Val)
  | planNext (o : Nat) (fs plan mode : Val)
  | joinNext (o : Nat) (fs js : Val)
  | joinRec (o : Nat) (fs : Val) (j : Nat) (js : Val)
  | cancelNext (o : Nat) (todo : Val)
  | drainK (o : Nat)
  | next (o i : Nat) (rest : Val)
  /-- `poll => poll(op).map(record)` in script `i` (an `offer` first records `offerStart`). -/
  | opBody (o i : Nat) (op : Val)
  /-- `r => record (tag, i, r)`. -/
  | recK (i tag : Nat)
  /-- `_ => record (tag, i, x)`. -/
  | recC (i tag : Nat) (x : Val)
  /-- `b => record (tryOffered, i, (x, b))`. -/
  | recTO (i : Nat) (x : Val)
  /-- `rest => record (offeredN, i, (l, rest))`. -/
  | recON (i : Nat) (l : Val)
  /-- `_ => poll(q.offer*(x)).map(record offered)` after `offerStart`. -/
  | offerPoll (o i : Nat) (op : Val) (m p : Nat)
  deriving DecidableEq, Repr

def DH.toVal : DH → Val
  | .afterNew s p m => cloVal hns 0 [s, p, m]
  | .startNext o fs r p m => cloVal hns 1 [.fn o, fs, r, p, m]
  | .planCancel o fs i p m => cloVal hns 2 [.fn o, fs, .nat i, p, m]
  | .planNext o fs p m => cloVal hns 3 [.fn o, fs, p, m]
  | .joinNext o fs js => cloVal hns 4 [.fn o, fs, js]
  | .joinRec o fs j js => cloVal hns 5 [.fn o, fs, .nat j, js]
  | .cancelNext o t => cloVal hns 6 [.fn o, t]
  | .drainK o => cloVal hns 7 [.fn o]
  | .next o i r => cloVal hns 8 [.fn o, .nat i, r]
  | .opBody o i op => cloVal hns 9 [.fn o, .nat i, op]
  | .recK i t => cloVal hns 10 [.nat i, .nat t]
  | .recC i t x => cloVal hns 11 [.nat i, .nat t, x]
  | .recTO i x => cloVal hns 12 [.nat i, x]
  | .recON i l => cloVal hns 13 [.nat i, l]
  | .offerPoll o i op m p => cloVal hns 14 [.fn o, .nat i, op, .poll m p]

def DH.ofFields : Nat → List Val → Option DH
  | 0, [s, p, m] => some (.afterNew s p m)
  | 1, [.fn o, fs, r, p, m] => some (.startNext o fs r p m)
  | 2, [.fn o, fs, .nat i, p, m] => some (.planCancel o fs i p m)
  | 3, [.fn o, fs, p, m] => some (.planNext o fs p m)
  | 4, [.fn o, fs, js] => some (.joinNext o fs js)
  | 5, [.fn o, fs, .nat j, js] => some (.joinRec o fs j js)
  | 6, [.fn o, t] => some (.cancelNext o t)
  | 7, [.fn o] => some (.drainK o)
  | 8, [.fn o, .nat i, r] => some (.next o i r)
  | 9, [.fn o, .nat i, op] => some (.opBody o i op)
  | 10, [.nat i, .nat t] => some (.recK i t)
  | 11, [.nat i, .nat t, x] => some (.recC i t x)
  | 12, [.nat i, x] => some (.recTO i x)
  | 13, [.nat i, l] => some (.recON i l)
  | 14, [.fn o, .nat i, op, .poll m p] => some (.offerPoll o i op m p)
  | _, _ => none

def DH.id (l : DH) : Nat := 2 * valToNat l.toVal + 1
def DH.fn (l : DH) : Fn := .user l.id

def DH.ofId? (id : Nat) : Option DH :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == hns then DH.ofFields tag fs else none
    | none => none
  else none

/-! ## Terms -/

/-- `IO.cede` `n` times. -/
def cedes : Nat → IO
  | 0 => .pure .unit
  | n + 1 => .flatMap .cede (DH.next 0 0 (listV (List.replicate n Op.cede.toVal))).fn

/-- The program of one operation of script `i` on object `o`. -/
def opIO (o i : Nat) : Op → IO
  | .cede => .cede
  | op => .uncancelable (DH.opBody o i op.toVal).fn

/-- Script `i`: its operations in sequence. -/
def scriptIO (o i : Nat) : List Val → IO
  | [] => .pure .unit
  | op :: rest =>
    match Op.ofVal? op with
    | some op => .flatMap (opIO o i op) (DH.next o i (listV rest)).fn
    | none => .error { code := 999999, kind := .fatal }

/-- Drain: `tryTake(Front)` until `None`. -/
def drainIO (o : Nat) : IO := .flatMap (drainTry o) (DH.drainK o).fn

/-- Cancel the fibers `todo` in order, then drain. -/
def cancelAllIO (v : View) (o : Nat) : List Val → IO
  | [] => drainIO o
  | .fiber f :: rest => .flatMap (IO.cancelOf f (v.outcome f)) (DH.cancelNext o (listV rest)).fn
  | _ :: rest => .flatMap (.pure .unit) (DH.cancelNext o (listV rest)).fn

def endIO (v : View) (o : Nat) (fs : List Val) : Mode → IO
  | .cancelAll => cancelAllIO v o fs
  | .join js => .flatMap (.pure .unit) (DH.joinNext o (listV fs) (listV (js.map .nat))).fn

def planIO (v : View) (o : Nat) (fs : List Val) (plan : List Val) (mode : Val) : IO :=
  match plan with
  | [] =>
    match Mode.ofVal? mode with
    | some m => endIO v o fs m
    | none => .error { code := 999999, kind := .fatal }
  | .pair (.nat n) (.nat i) :: rest =>
    .flatMap (cedes n) (DH.planCancel o (listV fs) i (listV rest) mode).fn
  | _ => .error { code := 999999, kind := .fatal }

/-- The root program. -/
def rootIO (t : Tgt) (v : Nat) (scripts : List (List Op)) (plan : List (Nat × Nat)) (mode : Mode) : IO :=
  .flatMap (newIO v t)
    (DH.afterNew (listV (scripts.map fun s => listV (s.map Op.toVal)))
      (listV (plan.map fun (n, i) => .pair (.nat n) (.nat i))) mode.toVal).fn

private def ret (v : Val) (es : List UserEffect := []) : UserResult := { effects := es, out := .ret v }
private def prog (p : IO) : UserResult := { out := .prog p }
def illTyped : UserResult := { out := .throw { code := 999999, kind := .fatal } }

/-- An event value: tag, script index (`0` for the drain), value. -/
def ev (tag i : Nat) (x : Val) : Val := .pair (.nat tag) (.pair (.nat i) x)

/-- The recording continuation of a (non-`offer`) operation. -/
def recOf (i : Nat) : DOp → Fn
  | .offer _ x => (DH.recC i evOffered x).fn
  | .tryOffer _ x => (DH.recTO i x).fn
  | .take _ => (DH.recK i evTook).fn
  | .tryTake _ => (DH.recK i evTryTook).fn
  | .reverse => (DH.recC i evReversed .unit).fn
  | .size => (DH.recK i evSize).fn
  | .tryOfferN _ l => (DH.recON i (listV l)).fn
  | .tryTakeN _ _ => (DH.recK i evTookN).fn

def DH.call (l : DH) (arg : Val) (v : View) : UserResult :=
  match l with
  | .afterNew s p m =>
    match arg, unlistV s with
    | .fn o, some [] => prog (planIO v o [] ((unlistV p).getD []) m)
    | .fn o, some (s0 :: rest) =>
      prog (.flatMap (.start (scriptIO o 0 ((unlistV s0).getD []))) (DH.startNext o (listV []) (listV rest) p m).fn)
    | _, _ => illTyped
  | .startNext o fs r p m =>
    let fs' := (unlistV fs).getD [] ++ [arg]
    match unlistV r with
    | some [] => prog (planIO v o fs' ((unlistV p).getD []) m)
    | some (s :: rest) =>
      prog (.flatMap (.start (scriptIO o fs'.length ((unlistV s).getD []))) (DH.startNext o (listV fs') (listV rest) p m).fn)
    | none => illTyped
  | .planCancel o fs i p m =>
    match ((unlistV fs).getD [])[i]? with
    | some (.fiber f) => prog (.flatMap (IO.cancelOf f (v.outcome f)) (DH.planNext o fs p m).fn)
    | _ => prog (planIO v o ((unlistV fs).getD []) ((unlistV p).getD []) m)
  | .planNext o fs p m => prog (planIO v o ((unlistV fs).getD []) ((unlistV p).getD []) m)
  | .joinNext o fs js =>
    match unlistV js with
    | some (.nat j :: rest) =>
      match ((unlistV fs).getD [])[j]? with
      | some (.fiber f) => prog (.flatMap (IO.joinOf f (v.outcome f)) (DH.joinRec o fs j (listV rest)).fn)
      | _ => prog (.flatMap (.pure .unit) (DH.joinNext o fs (listV rest)).fn)
    | _ => prog (cancelAllIO v o ((unlistV fs).getD []))
  | .joinRec o fs j js =>
    { effects := [.emit (ev evJoined j arg)], out := .prog (.flatMap (.pure .unit) (DH.joinNext o fs js).fn) }
  | .cancelNext o t => prog (cancelAllIO v o ((unlistV t).getD []))
  | .drainK o =>
    match arg with
    | .some x => { effects := [.emit (ev evDrained 0 x)], out := .prog (drainIO o) }
    | _ => prog (.pure .unit)
  | .next o i r => prog (scriptIO o i ((unlistV r).getD []))
  | .opBody o i op =>
    match arg, Op.ofVal? op with
    | .poll m p, some (.op (.offer fr x)) =>
      prog (.flatMap (.delay (DH.recC i evOfferStart x).fn) (DH.offerPoll o i (DOp.offer fr x).toVal m p).fn)
    | .poll m p, some (.op d) => prog (.map (IO.applyPoll (opProg o d) m p) (recOf i d))
    | _, _ => illTyped
  | .offerPoll o i op m p =>
    match DOp.ofVal? op with
    | some d => prog (.map (IO.applyPoll (opProg o d) m p) (recOf i d))
    | none => illTyped
  | .recK i t => ret .unit [.emit (ev t i arg)]
  | .recC i t x => ret .unit [.emit (ev t i x)]
  | .recTO i x => ret .unit [.emit (ev evTryOffered i (.pair x arg))]
  | .recON i l => ret .unit [.emit (ev evOfferedN i (.pair l arg))]

/-- The harness closures; any other id throws (no user code). -/
def harnessU : UserEnv :=
  { call := fun id arg refs =>
      match DH.ofId? id with
      | some l => l.call arg { refs }
      | none => illTyped
    callV := fun id arg v =>
      match DH.ofId? id with
      | some l => l.call arg v
      | none => illTyped }

/-- The environment: dequeue, priority queue (order `le`) and queue closures, the harness. -/
def henv (le : Val → Val → Bool) : UserEnv :=
  CatsEffectInLean.Std.Dequeue.env (PQueue.env le (QueueFactory.env harnessU))

/-- The outcome set of a harness root. -/
def runs (le : Val → Val → Bool) (t : Tgt) (v : Nat) (scripts : List (List Op)) (plan : List (Nat × Nat))
    (mode : Mode) (o : Obs) : Prop :=
  outcomesP {} counterMaskModel (henv le) (rootIO t v scripts plan mode) o

/-! ## Reading the trace -/

/-- The events in emission order: (tag, script index, value). -/
def events (out : List Val) : List (Nat × Nat × Val) :=
  out.reverse.filterMap fun
    | .pair (.nat t) (.pair (.nat i) x) => some (t, i, x)
    | _ => none

/-- The accepted elements of a `tryOffer*N(l)` that returned `rest`: `l` without the suffix `rest`. -/
def acceptedN (l rest : Val) : List Val :=
  let l := (unlistV l).getD []
  l.take (l.length - ((unlistV rest).getD []).length)

/-- The elements that offers put in, in record order. -/
def offeredOf (out : List Val) : List Val :=
  (events out).flatMap fun
    | (0, _, x) => [x]
    | (3, _, .pair x (.bool true)) => [x]
    | (9, _, .pair l rest) => acceptedN l rest
    | _ => []

/-- The elements of the `offer`s that started. -/
def startedOf (out : List Val) : List Val :=
  (events out).filterMap fun
    | (6, _, x) => some x
    | _ => none

/-- The elements that left the structure, in record order. -/
def removedOf (out : List Val) : List Val :=
  (events out).flatMap fun
    | (1, _, x) => [x]
    | (2, _, .some x) => [x]
    | (4, _, x) => [x]
    | (10, _, l) => (unlistV l).getD []
    | _ => []

/-- The elements removed by script `c` (`some i`) or by the drain (`none`). -/
def removedBy (out : List Val) (c : Option Nat) : List Val :=
  (events out).flatMap fun
    | (1, i, x) => if c = some i then [x] else []
    | (2, i, .some x) => if c = some i then [x] else []
    | (10, i, l) => if c = some i then (unlistV l).getD [] else []
    | (4, _, x) => if c = none then [x] else []
    | _ => []

/-- The drained elements, in order. -/
def drainedOf (out : List Val) : List Val :=
  (events out).filterMap fun
    | (4, _, x) => some x
    | _ => none

/-- All elements that a script offers. -/
def offersOf (s : List Op) : List Val :=
  s.flatMap fun
    | .op (.offer _ x) => [x]
    | .op (.tryOffer _ x) => [x]
    | .op (.tryOfferN _ l) => l
    | _ => []

def allOffers (scripts : List (List Op)) : List Val := (scripts.map offersOf).flatten

def takes (s : List Op) : Bool :=
  s.any fun | .op (.take _) | .op (.tryTake _) | .op (.tryTakeN _ _) => true | _ => false

/-- A pure producer: only `offer`s (either end). -/
def producer (s : List Op) : Prop := ∀ op ∈ s, ∃ fr x, op = .op (.offer fr x)

/-- A pure consumer: only `take`s (either end). -/
def consumer (s : List Op) : Prop := ∀ op ∈ s, ∃ bk, op = .op (.take bk)

/-- The `Queue` methods (`offer` = `offerBack`, `tryOffer`, `take` = `takeFront`, `tryTake`, `size`),
and `cede`. -/
def QueueOp : Op → Prop
  | .op (.offer false _) | .op (.tryOffer false _) | .op (.take false) | .op (.tryTake false) | .op .size
  | .cede => True
  | _ => False

/-- The methods of a `PQueue` (`P:217-270`) and `cede`. -/
def PqOp : Op → Prop
  | .op d => (toP d).isSome
  | .cede => True

/-- `tryTake*N(Some(n))` needs `n >= 1` (`D:382-386`); here `n = 0` is `None`, so every op is valid. -/
def DqKind (t : Tgt) : Prop := (∃ cap, t = .dq cap) ∨ t = .dqU

def PqKind (t : Tgt) : Prop := (∃ cap, t = .pq cap) ∨ t = .pqU

/-- The capacity of a target. -/
def capOf : Tgt → Nat
  | .dq cap | .pq cap => cap
  | .dqU | .pqU => CatsEffectInLean.Std.Dequeue.intMax
  | .q _ => 0

def SubMulti (l₁ l₂ : List Val) : Prop := ∀ x ∈ l₁, l₁.count x ≤ l₂.count x

def QuietBlock (o : Obs) : Prop :=
  o.summary = .blocked ∧ SubMulti (offeredOf o.out) (removedOf o.out) ∧ SubMulti (startedOf o.out) (offeredOf o.out)

def takers (scripts : List (List Op)) : List Nat :=
  (List.range scripts.length).filter fun i => match scripts[i]? with | some s => takes s | none => false

def JoinsSucceeded (out : List Val) (js : List Nat) (plan : List (Nat × Nat)) : Prop :=
  ∀ i ∈ js, (∀ p ∈ plan, p.2 ≠ i) → ∃ v, (evJoined, i, Val.ocSucceeded v) ∈ events out

/-! ## Generic safety and liveness statements (variant `v`, order `le`, family `fam`, ops `ops`) -/

def NoLossV (le : Val → Val → Bool) (v : Nat) (fam : Tgt → Prop) : Prop :=
  ∀ t scripts plan, fam t → ∀ o, runs le t v scripts plan .cancelAll o →
    o.summary = .done (.succeeded .unit) → SubMulti (offeredOf o.out) (removedOf o.out)

def NoDupV (le : Val → Val → Bool) (v : Nat) (fam : Tgt → Prop) (ops : Op → Prop) : Prop :=
  ∀ t scripts plan mode, fam t → (∀ s ∈ scripts, ∀ op ∈ s, ops op) → ∀ o, runs le t v scripts plan mode o →
    SubMulti (removedOf o.out) (allOffers scripts)

def NoDeadlockV (le : Val → Val → Bool) (v : Nat) (fam : Tgt → Prop) (ops : Op → Prop) : Prop :=
  ∀ t scripts plan, fam t → (∀ s ∈ scripts, ∀ op ∈ s, ops op) → ∀ o, runs le t v scripts plan .cancelAll o →
    o.summary = .done (.succeeded .unit)

def TakerLivenessV (le : Val → Val → Bool) (v : Nat) (fam : Tgt → Prop) (ops : Op → Prop) : Prop :=
  ∀ t scripts plan, fam t →
    (∀ s ∈ scripts, (producer s ∨ consumer s) ∧ ∀ op ∈ s, ops op) →
    (∀ p ∈ plan, ∀ s, scripts[p.2]? = some s → consumer s) →
    ∀ o, runs le t v scripts plan (.join (takers scripts)) o →
      (o.summary = .done (.succeeded .unit) ∧ JoinsSucceeded o.out (takers scripts) plan) ∨ QuietBlock o

/-- Every op (the dequeue statements: all dequeue methods). -/
def AnyOp (_ : Op) : Prop := True

/-! ## Statement 1: the sequential specification of `Dequeue` -/

/-- The specification of one operation on the deque `q` (front first) with capacity `c`: `none` =
it blocks forever; else the events and the new deque. `tryOffer*N` offers each element with the
method of its end (Scaladoc `D:433-445`, `D:468-480`: "recursively runs `tryOffer`"). -/
def dqSpecOp (c : Nat) (q : List Val) : DOp → Option (List (Nat × Nat × Val) × List Val)
  | .offer fr x =>
    if q.length < c then some ([(6, 0, x), (0, 0, x)], if fr then x :: q else q ++ [x]) else none
  | .tryOffer fr x =>
    if q.length < c then some ([(3, 0, .pair x (.bool true))], if fr then x :: q else q ++ [x])
    else some ([(3, 0, .pair x (.bool false))], q)
  | .take bk =>
    match (if bk then q.getLast? else q.head?) with
    | some a => some ([(1, 0, a)], if bk then q.dropLast else q.tail)
    | none => none
  | .tryTake bk =>
    match (if bk then q.getLast? else q.head?) with
    | some a => some ([(2, 0, .some a)], if bk then q.dropLast else q.tail)
    | none => some ([(2, 0, .none)], q)
  | .reverse => some ([(8, 0, .unit)], q.reverse)
  | .size => some ([(5, 0, .nat q.length)], q)
  | .tryOfferN fr l =>
    -- the accepted prefix: as many as fit
    let k := min l.length (c - q.length)
    let acc := l.take k
    let q' := if fr then acc.reverse ++ q else q ++ acc
    some ([(9, 0, .pair (listV l) (listV (l.drop k)))], q')
  | .tryTakeN bk n =>
    let lim := if n == 0 then CatsEffectInLean.Std.Dequeue.intMax else n
    let k := min lim q.length
    let taken := if bk then (q.drop (q.length - k)).reverse else q.take k
    some ([(10, 0, listV taken)], if bk then q.take (q.length - k) else q.drop k)

/-- The specification of a script: events, and `true` if the run blocks. After the script: the
`joined` event, then the drain of the deque from the front. -/
def dqSpecRun (c : Nat) : List Val → List Op → List (Nat × Nat × Val) × Bool
  | q, [] => ((7, 0, .ocSucceeded .unit) :: q.map fun a => (4, 0, a), false)
  | q, .cede :: rest => dqSpecRun c q rest
  | q, .op d :: rest =>
    match dqSpecOp c q d with
    | some (es, q') => let t := dqSpecRun c q' rest; (es ++ t.1, t.2)
    | none => ((match d with | .offer _ x => [(6, 0, x)] | _ => []), true)

/-- The domain of statement 1: `tryOfferFrontN` with at most one element (statement 2 has the rest). -/
def SeqOp : Op → Prop
  | .op (.tryOfferN true l) => l.length ≤ 1
  | _ => True

/-- Statement 1 with variant `v`. -/
def DqSeqSpecV (v : Nat) : Prop :=
  ∀ t s, DqKind t → (∀ op ∈ s, SeqOp op) → ∀ o, runs PQueue.natLe t v [s] [] (.join [0]) o →
    events o.out = (dqSpecRun (capOf t) [] s).1 ∧
      o.summary = (if (dqSpecRun (capOf t) [] s).2 then .blocked else .done (.succeeded .unit))

/-! ## Statement 2: `tryOfferFrontN` puts the list at the front (CE-0120) -/

/-- The script of statement 2: `offerBack` each of `xs`, then `tryOfferFrontN(l)`. -/
def atFrontScript (xs l : List Val) : List Op := xs.map (fun x => .op (.offer false x)) ++ [.op (.tryOfferN true l)]

/-- Statement 2 with variant `v`: with room for all, every run that stops ends `Succeeded`, the
`tryOfferFrontN` returned `[]`, and the drain gives the elements of `l` (any order), then `xs`. -/
def DqAtFrontV (v : Nat) : Prop :=
  ∀ t xs l, DqKind t → xs.length + l.length ≤ capOf t →
    ∀ o, runs PQueue.natLe t v [atFrontScript xs l] [] (.join [0]) o →
      o.summary = .done (.succeeded .unit) ∧ (evOfferedN, 0, Val.pair (listV l) (listV [])) ∈ events o.out ∧
        ((drainedOf o.out).take l.length).Perm l ∧ (drainedOf o.out).drop l.length = xs

/-! ## Statement 5: FIFO for the `Queue` methods -/

def FifoV (le : Val → Val → Bool) (v : Nat) (fam : Tgt → Prop) : Prop :=
  ∀ t scripts plan, fam t → (∀ s ∈ scripts, ∀ op ∈ s, QueueOp op) → (allOffers scripts).Nodup →
    ∀ o, runs le t v scripts plan .cancelAll o →
      ∀ c : Option Nat, ∀ s ∈ scripts, ((removedBy o.out c).filter (· ∈ offersOf s)).Sublist (offersOf s)

/-! ## Statement 8: `Dequeue` and `Queue` twins -/

def twinPairs (cap : Nat) : List (Tgt × Tgt) :=
  [(.dq cap, .q (.boundedConc cap)), (.dqU, .q .unboundedConc)]

/-- Every halt of `a` is a halt of `b` with the same summary and trace. The variant `v` applies to
the dequeue side only (`newIO` ignores it for a track Q queue). -/
def SameResultsV (v : Nat) (a b : Tgt) (s : List Op) : Prop :=
  ∀ o, runs PQueue.natLe a v [s] [] (.join [0]) o →
    ∃ o', runs PQueue.natLe b v [s] [] (.join [0]) o' ∧ o'.summary = o.summary ∧ o'.out = o.out

/-- Statement 8 with variant `v` of the dequeue (review batch 20, C3: a one-sided wrong function
has a kernel refutation, `Proofs/Phase7/DequeueTwin.lean`). -/
def DqQueueTwinV (v : Nat) : Prop :=
  ∀ cap, 1 ≤ cap → ∀ p ∈ twinPairs cap, ∀ s, (∀ op ∈ s, QueueOp op) →
    SameResultsV v p.1 p.2 s ∧ SameResultsV v p.2 p.1 s

def dqQueueTwin : Prop := DqQueueTwinV 0

/-! ## Statement 9: the sequential specification of `PQueue` -/

/-- A lawful order on the values `xs` (`cats.kernel.Order` laws: reflexive, total, transitive),
and antisymmetric (equal priority = equal value; `P:230-231`). -/
def TotalOrderOn (le : Val → Val → Bool) (xs : List Val) : Prop :=
  (∀ a ∈ xs, le a a = true) ∧
  (∀ a ∈ xs, ∀ b ∈ xs, le a b = true ∨ le b a = true) ∧
  (∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, le a b = true → le b c = true → le a c = true) ∧
  (∀ a ∈ xs, ∀ b ∈ xs, le a b = true → le b a = true → a = b)

/-- The least element of a bag (the first one that is below all others). -/
def minOf (le : Val → Val → Bool) (q : List Val) : Option Val :=
  q.find? fun a => q.all fun b => le a b

/-- The specification of one operation on the bag `q` with capacity `c`. -/
def pqSpecOp (le : Val → Val → Bool) (c : Nat) (q : List Val) : PQueue.POp → Option (List (Nat × Nat × Val) × List Val)
  | .offer x => if q.length < c then some ([(6, 0, x), (0, 0, x)], q ++ [x]) else none
  | .tryOffer x =>
    if q.length < c then some ([(3, 0, .pair x (.bool true))], q ++ [x]) else some ([(3, 0, .pair x (.bool false))], q)
  | .take =>
    match minOf le q with
    | some a => some ([(1, 0, a)], q.erase a)
    | none => none
  | .tryTake =>
    match minOf le q with
    | some a => some ([(2, 0, .some a)], q.erase a)
    | none => some ([(2, 0, .none)], q)
  | .size => some ([(5, 0, .nat q.length)], q)
  | .tryOfferN l =>
    let k := min l.length (c - q.length)
    some ([(9, 0, .pair (listV l) (listV (l.drop k)))], q ++ l.take k)
  | .tryTakeN n =>
    let lim := if n == 0 then CatsEffectInLean.Std.Dequeue.intMax else n
    let k := min lim q.length
    let rec go : Nat → List Val → List Val × List Val
      | 0, q => ([], q)
      | j + 1, q => match minOf le q with
        | some a => let r := go j (q.erase a); (a :: r.1, r.2)
        | none => ([], q)
    let r := go k q
    some ([(10, 0, listV r.1)], r.2)

/-- The drain in priority order. -/
def pqDrain (le : Val → Val → Bool) : Nat → List Val → List (Nat × Nat × Val)
  | 0, _ => []
  | n + 1, q => match minOf le q with
    | some a => (4, 0, a) :: pqDrain le n (q.erase a)
    | none => []

def pqSpecRun (le : Val → Val → Bool) (c : Nat) : List Val → List Op → List (Nat × Nat × Val) × Bool
  | q, [] => ((7, 0, .ocSucceeded .unit) :: pqDrain le q.length q, false)
  | q, .cede :: rest => pqSpecRun le c q rest
  | q, .op d :: rest =>
    match toP d with
    | some p =>
      match pqSpecOp le c q p with
      | some (es, q') => let t := pqSpecRun le c q' rest; (es ++ t.1, t.2)
      | none => ((match p with | .offer x => [(6, 0, x)] | _ => []), true)
    | none => ([], true)

/-- Statement 9 with variant `v`. -/
def PqSeqSpecV (v : Nat) : Prop :=
  ∀ le t s, PqKind t → (∀ op ∈ s, PqOp op) → TotalOrderOn le (offersOf s) →
    ∀ o, runs le t v [s] [] (.join [0]) o →
      events o.out = (pqSpecRun le (capOf t) [] s).1 ∧
        o.summary = (if (pqSpecRun le (capOf t) [] s).2 then .blocked else .done (.succeeded .unit))

/-! ## The registered statements (`v = 0`) -/

def dqSeqSpec : Prop := DqSeqSpecV 0
def dqAtFront : Prop := DqAtFrontV 0
def dqNoLoss : Prop := NoLossV PQueue.natLe 0 DqKind
def dqNoDup : Prop := NoDupV PQueue.natLe 0 DqKind AnyOp
def dqFifo : Prop := FifoV PQueue.natLe 0 DqKind
def dqNoDeadlock : Prop := NoDeadlockV PQueue.natLe 0 DqKind AnyOp
def dqTakerLiveness : Prop := TakerLivenessV PQueue.natLe 0 DqKind AnyOp

def pqSeqSpec : Prop := PqSeqSpecV 0
def pqNoLoss : Prop := ∀ le, NoLossV le 0 PqKind
def pqNoDup : Prop := ∀ le, NoDupV le 0 PqKind PqOp
def pqNoDeadlock : Prop := ∀ le, NoDeadlockV le 0 PqKind PqOp
def pqTakerLiveness : Prop := ∀ le, TakerLivenessV le 0 PqKind PqOp

/-! ## Statements 3b, 10b: `noLoss` without `tryTake*N`

`dqNoLoss` and `pqNoLoss` are refuted (CE-0121): `tryTake*N` is a loop of `tryTake` steps with no
mask (`Dequeue.scala:359-377`, `QueueSource.scala:61-77`), so a cancel between two steps loses the
elements that the loop took. The statements below are `noLoss` for scripts with no `tryTake*N`
(the other methods, `take` included, keep the claim of issue #2920: a canceled `take` either does
not remove the element or returns it). -/

/-- Not a batch take (`tryTakeBackN`, `tryTakeFrontN`, `tryTakeN`). -/
def notTakeNB : Op → Bool
  | .op (.tryTakeN _ _) => false
  | _ => true

abbrev NotTakeN (op : Op) : Prop := notTakeNB op = true

/-- `NoLossV` for scripts whose operations meet `ops`. -/
def NoLossOpsV (le : Val → Val → Bool) (v : Nat) (fam : Tgt → Prop) (ops : Op → Prop) : Prop :=
  ∀ t scripts plan, fam t → (∀ s ∈ scripts, ∀ op ∈ s, ops op) → ∀ o, runs le t v scripts plan .cancelAll o →
    o.summary = .done (.succeeded .unit) → SubMulti (offeredOf o.out) (removedOf o.out)

def dqNoLossNoTakeN : Prop := NoLossOpsV PQueue.natLe 0 DqKind NotTakeN
def pqNoLossNoTakeN : Prop := ∀ le, NoLossOpsV le 0 PqKind NotTakeN

/-! ## Statement 14: `noLoss` of the track Q queues with `tryTakeN` (review batch 20, C6)

Track Q's statements `std.Queue.{Concurrent,Async}.noLoss` (`Props/Phase7/Queue.lean`) have no
`tryTakeN` op. This harness has one: for a track Q queue, `tryTakeN(maxN)` is
`QueueFactory.tryTakeNIO`: the default `QueueSource.tryTakeN(maxN, tryTake)` (`QS:53-54`,
`QS:61-77`, a loop of `tryTake` with no mask) for `AbstractQueue`, `Synchronous` and
`UnboundedAsyncQueue` (`Q:871`, no override; the queue of `Queue.unbounded[IO]`), and the override
of `BaseBoundedAsyncQueue` (`Q:700-737`, one `F.delay`) for `BoundedAsyncQueue`. The kinds are
those of track Q's `ConcKeep` and `AsyncKeep` (the queues that never drop). -/

/-- The track Q queues of `ConcKeep` and `AsyncKeep` (`Props/Phase7/Queue.lean`). -/
def QTakeNKind (t : Tgt) : Prop :=
  (∃ cap, 1 ≤ cap ∧ t = .q (.boundedConc cap)) ∨ t = .q .unboundedConc ∨ t = .q .synchronous ∨
    (∃ cap, 1 < cap ∧ cap < QueueFactory.asyncLimit ∧ t = .q (.bounded cap)) ∨ t = .q .unbounded

/-- The `Queue` methods and `tryTakeN` (`tryTakeFrontN` is the dequeue name of the same op). -/
def QTakeNOp (op : Op) : Prop := QueueOp op ∨ ∃ n, op = .op (.tryTakeN false n)

def qNoLossTakeN : Prop := NoLossOpsV PQueue.natLe 0 QTakeNKind QTakeNOp

end CatsEffectInLean.Props.Phase7.Dequeue
