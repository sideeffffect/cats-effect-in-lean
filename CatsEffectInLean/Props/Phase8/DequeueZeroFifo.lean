import CatsEffectInLean.Props.Phase7.Dequeue
/-!
# `Dequeue.bounded(0)`: the zero-capacity FIFO test of `Queue` (Phase 8, track N8)

`Dequeue extends Queue` (`std/shared/src/main/scala/cats/effect/std/Dequeue.scala:27` at `v3.7.1`).
`Queue.bounded(0)` gives `Queue.synchronous` (`Queue.scala:74-91`). Commit `78138221d1`
("Reimplemented `Queue.synchronous` to resolve fifo issues", PR 3194) added the test
"respect fifo order with zero capacity" to the bounded `Queue` tests (`QueueSuite.scala:155-167`):

```scala
q <- constructor(0)
_ <- 0.until(5).toList traverse { i => (IO.sleep(i.millis) *> q.offer(i)).start }
_ <- IO.sleep(10.millis)
results <- q.take.replicateA(5)
// must completeAs(List(0, 1, 2, 3, 4))
```

`DequeueSuite` has no such test, and `Dequeue.bounded(0)` keeps the old `BoundedDequeue` logic: a
`take` that finds an element and a waiting offerer releases the next offerer (`D:208-212`). That
offerer finds no taker and no room (`D:163`), and goes back to the end of the offerer queue
(`D:180`). So the offerers lose their order.

## The harness (namespace 164)

`rootZ t k`, a mirror of the test with `k` offerers and the target `t` of the track D harness
(`Props/Phase7/Dequeue.lean`):
1. `q <- factory(t)` (v3.7.1, variant 0).
2. For `i` in `0 until k`: `(IO.sleep(i) *> q.offer(i)).start`.
3. `IO.sleep(2 * k)`.
4. `q.take` `k` times; the root returns the list of the results.

The model moves time only when no fiber can run (`Model/Sched.lean`), as `TestControl` does. So
at step 4 the `k` offerers wait in the order of their sleeps, for every schedule.

## Statement

`ZeroFifoT t`: for every `k`, every schedule and every fuel, if the root succeeds with `r`, then
`r = [0, 1, ..., k - 1]`. Registered: `dqZeroFifo := ZeroFifoT (.dq 0)` (`Dequeue.bounded(0)`).
The twin `ZeroFifoT (.q .synchronous)` is the CE test itself (`QueueSuite.scala:35`, `:155-167`).
-/

namespace CatsEffectInLean.Props.Phase8.DequeueZeroFifo

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Std
open CatsEffectInLean.Std.Dequeue (DOp)
open CatsEffectInLean.Props.Phase7.Dequeue (Tgt newIO opProg henv)

/-- The harness namespace (track N8: 163..164). -/
def zns : Nat := 164

/-- The closures of the harness. -/
inductive ZL where
  /-- After the factory: start offerer `i` of `k`. -/
  | afterNew (k : Nat)
  /-- After `start` of offerer `i`: start the next one, or sleep and take. -/
  | startNext (o i k : Nat)
  /-- Offerer `i`: after its sleep, `q.offer(i)`. -/
  | offerK (o i : Nat)
  /-- After the root sleep: the first `take`. -/
  | takeAll (o k : Nat)
  /-- After a `take`: record the result; `n` takes remain. -/
  | took (o n : Nat) (acc : Val)

def ZL.toVal : ZL → Val
  | .afterNew k => cloVal zns 0 [.nat k]
  | .startNext o i k => cloVal zns 1 [.fn o, .nat i, .nat k]
  | .offerK o i => cloVal zns 2 [.fn o, .nat i]
  | .takeAll o k => cloVal zns 3 [.fn o, .nat k]
  | .took o n acc => cloVal zns 4 [.fn o, .nat n, acc]

def ZL.ofFields : Nat → List Val → Option ZL
  | 0, [.nat k] => some (.afterNew k)
  | 1, [.fn o, .nat i, .nat k] => some (.startNext o i k)
  | 2, [.fn o, .nat i] => some (.offerK o i)
  | 3, [.fn o, .nat k] => some (.takeAll o k)
  | 4, [.fn o, .nat n, acc] => some (.took o n acc)
  | _, _ => none

def ZL.id (l : ZL) : Nat := 2 * valToNat l.toVal + 1
def ZL.fn (l : ZL) : Fn := .user l.id

def ZL.ofId? (id : Nat) : Option ZL :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == zns then ZL.ofFields tag fs else none
    | none => none
  else none

/-- Offerer `i`: `IO.sleep(i) *> q.offer(i)`. -/
def offererIO (o i : Nat) : IO := .flatMap (.sleep i) (ZL.offerK o i).fn

/-- `q.take`, then the continuation. -/
def takeIO (o n : Nat) (acc : Val) : IO := .flatMap (opProg o (.take false)) (ZL.took o n acc).fn

/-- Start offerer `i` of `k`, or (`i = k`) sleep `2 * k` and take `k` times. -/
def startIO (o i k : Nat) : IO :=
  if i < k then .flatMap (.start (offererIO o i)) (ZL.startNext o (i + 1) k).fn
  else .flatMap (.sleep (2 * k)) (ZL.takeAll o k).fn

private def prog (p : IO) : UserResult := { out := .prog p }
def illTyped : UserResult := { out := .throw { code := 999999, kind := .fatal } }

def ZL.call (l : ZL) (arg : Val) : UserResult :=
  match l with
  | .afterNew k =>
    match arg with
    | .fn o => prog (startIO o 0 k)
    | _ => illTyped
  | .startNext o i k => prog (startIO o i k)
  | .offerK o i => prog (opProg o (.offer false (.nat i)))
  | .takeAll o k => if k == 0 then prog (.pure (listV [])) else prog (takeIO o k (listV []))
  | .took o n acc =>
    let acc' := (unlistV acc).getD [] ++ [arg]
    if n ≤ 1 then prog (.pure (listV acc')) else prog (takeIO o (n - 1) (listV acc'))

/-- The harness closures; any other id throws (no user code). -/
def harnessZ (u : UserEnv) : UserEnv :=
  { call := fun id arg refs =>
      match ZL.ofId? id with
      | some l => l.call arg
      | none => u.call id arg refs
    callV := fun id arg v =>
      match ZL.ofId? id with
      | some l => l.call arg
      | none => u.callV id arg v }

/-- The environment: the track D environment (order `natLe`) with the harness closures first. -/
def zenv : UserEnv := harnessZ (henv PQueue.natLe)

/-- The root: the factory, then the test. -/
def rootZ (t : Tgt) (k : Nat) : IO := .flatMap (newIO 0 t) (ZL.afterNew k).fn

/-- The CE zero-capacity FIFO test on target `t`, for every `k` and every schedule. -/
def ZeroFifoT (t : Tgt) : Prop :=
  ∀ (k : Nat) (o : Obs), outcomesP {} counterMaskModel zenv (rootZ t k) o →
    ∀ r, o.summary = .done (.succeeded r) → r = listV ((List.range k).map Val.nat)

/-- Registered: `Dequeue.bounded(0)` passes the zero-capacity FIFO test of `Queue`. -/
def dqZeroFifo : Prop := ZeroFifoT (.dq 0)

end CatsEffectInLean.Props.Phase8.DequeueZeroFifo
