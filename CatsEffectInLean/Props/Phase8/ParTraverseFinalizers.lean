import CatsEffectInLean.Props.Phase6.ParTraverse

/-!
# `parTraverseN`: the workers finish before the traversal returns (Phase 8, batch 8.6, track N)

Model: `CatsEffectInLean/Model/ParTraverse.lean`, the kernel default `GenConcurrent#parTraverseN`
(`kernel/shared/src/main/scala/cats/effect/kernel/GenConcurrent.scala:145-249`) with the `IO`
operations (`IO.parTraverseN`, `core/shared/src/main/scala/cats/effect/IO.scala:1593-1594`).

## Sources of the claim

* Twin (source (a)): `parTraverseN_` (`GenConcurrent.scala:263-337`) waits for every started
  worker before it returns, also in the error case: `awaitAll` races `preempt.get.void *> cancelAll`
  (`:308-316`), and `cancelAll` is `parTraverse_(_.cancel)` (`:272`); `cancel` waits for the
  finalizers (backpressure). `IOSuite` "parTraverseN_ - run finalizers when a task errors after
  everything started" (`tests/shared/src/test/scala/cats/effect/IOSuite.scala:2158-2175`) asserts it.
  `IO.parTraverse` (via `both`, `GenSpawn.scala:474-490`) also cancels and waits for the sibling.
* The cancel path of `parTraverseN` itself: `results.flatMap(_.sequence).onCancel(cancelAllAndJoin)`
  (`GenConcurrent.scala:245`) joins every supervised worker; `IOSuite` "parTraverseN - wait for
  sibling finalizers after a task self-cancels" (`IOSuite.scala:1825-1892`) asserts it.
* The intent of the error path: commit `a127f71f5b` ("Fixed finalizer backpressure in error cases
  of parTraverseN") replaced `cancelAll(Some(e)).start` by `cancelAll(Some(e))` with the comment
  "we can't fire-and-forget this one because final results don't block on cancelation"
  (`GenConcurrent.scala:197-203`).

## Harness (namespace 150)

`f` is the Scala function

```scala
a => (IO(emit(Start(a))) *> IO.cede.replicateA_(k(a)) *> base(a)).onCancel(IO(emit(Fin(a))))
```

where `base(a)` is `IO { emit(Done(a)); v }` (`ok v`), `IO { emit(Done(a)); throw e }` (`err e`),
`IO.canceled` (`canc`) or `IO.never` (`never`). The behaviour table `bh : Val → Nat × Base` is the
one of the Phase 6 statements 5-7 (`Props.Phase6.ParTraverse.Base`). `Start`, `Done`, `Fin` are
the values `(0, a)`, `(1, a)`, `(2, a)` in `Heap.out`. A worker that emitted `Start(a)` is inside
its `onCancel` region, so it has finished exactly when it emitted `Done(a)` (it completed) or
`Fin(a)` (it was canceled or canceled itself). The harness holds no handle (no `WellFormed`
hypothesis needed).

## Statement

`parTraverseNWorkersFinished`: for all `HashSet` orders, all `n ≥ 1` (`require`, `:146`), all
inputs, all behaviour tables and all `PChoice` schedules: when the root completes (any outcome),
every worker that started has finished: for each input `a`, the number of `Start(a)` events is at
most the number of `Done(a)` and `Fin(a)` events. No hypothesis on the behaviours: a fatal error
stops the run with `fatal`, not `done`.
-/

namespace CatsEffectInLean.Props.Phase8.ParTraverseFinalizers

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Model.ParTraverse
open CatsEffectInLean.Props.Phase6.ParTraverse (Base)

/-- The namespace of the harness closures (track N: 150..154). -/
def fns : Nat := 150

/-- The marker values in `Heap.out`. -/
def startV (a : Val) : Val := .pair (.nat 0) a
def doneV (a : Val) : Val := .pair (.nat 1) a
def finV (a : Val) : Val := .pair (.nat 2) a

/-- The harness closures: `body` is `f`; `start a` / `fin a` the thunks that emit `Start(a)` /
`Fin(a)`; `step a k` the rest of `f(a)` after `Start(a)` with `k` cedes left; `ok a v` / `err a e`
the thunks of the `ok` / `err` bases. -/
inductive FL where
  | body
  | start (a : Val)
  | step (a : Val) (k : Nat)
  | fin (a : Val)
  | ok (a v : Val)
  | err (a : Val) (e : Err)
  deriving DecidableEq, Repr

def FL.toVal : FL → Val
  | .body => cloVal fns 0 []
  | .start a => cloVal fns 1 [a]
  | .step a k => cloVal fns 2 [a, .nat k]
  | .fin a => cloVal fns 3 [a]
  | .ok a v => cloVal fns 4 [a, v]
  | .err a e => cloVal fns 5 [a, .err e]

def FL.id (l : FL) : Nat := 2 * valToNat l.toVal + 1

def FL.fn (l : FL) : Fn := .user l.id

def FL.ofId? (id : Nat) : Option FL :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (150, 0, []) => some .body
    | some (150, 1, [a]) => some (.start a)
    | some (150, 2, [a, .nat k]) => some (.step a k)
    | some (150, 3, [a]) => some (.fin a)
    | some (150, 4, [a, v]) => some (.ok a v)
    | some (150, 5, [a, .err e]) => some (.err a e)
    | _ => none
  else none

/-- The base action of input `a`. -/
def baseIO (a : Val) : Base → IO
  | .ok v => .delay (FL.ok a v).fn
  | .err e => .delay (FL.err a e).fn
  | .canc => .canceled
  | .never => Timeout.neverIO

/-- `IO.cede` `k` times, then the base action of `a`. -/
def stepIO (bh : Val → Nat × Base) (a : Val) : Nat → IO
  | 0 => baseIO a (bh a).2
  | k + 1 => .flatMap .cede (FL.step a k).fn

/-- `f(a)`. -/
def bodyIO (bh : Val → Nat × Base) (a : Val) : IO :=
  .onCancel (.flatMap (.delay (FL.start a).fn) (FL.step a (bh a).1).fn) (.delay (FL.fin a).fn)

def finCall (bh : Val → Nat × Base) (id : Nat) (a : Val) : UserResult :=
  match FL.ofId? id with
  | some .body => { out := .prog (bodyIO bh a) }
  | some (.start a0) => { effects := [.emit (startV a0)], out := .ret .unit }
  | some (.step a0 k) => { out := .prog (stepIO bh a0 k) }
  | some (.fin a0) => { effects := [.emit (finV a0)], out := .ret .unit }
  | some (.ok a0 v) => { effects := [.emit (doneV a0)], out := .ret v }
  | some (.err a0 e) => { effects := [.emit (doneV a0)], out := .throw e }
  | none => { out := .throw { code := illCode, kind := .fatal } }

/-- The user code: `f` above and its closures, nothing else. -/
def finBehaved (bh : Val → Nat × Base) : UserEnv where
  call id a _ := finCall bh id a

/-- Every worker that emitted `Start(a)` emitted `Done(a)` or `Fin(a)` (counted per input). -/
def allFinished (as : List Val) (out : List Val) : Prop :=
  ∀ a ∈ as, out.count (startV a) ≤ out.count (doneV a) + out.count (finV a)

/-- The statement (module doc): when `parTraverseN` completes, every started worker has
finished. -/
def parTraverseNWorkersFinished : Prop :=
  ∀ (ord : List Val → List Val → List Val), (∀ all xs, (ord all xs).Perm xs) →
  ∀ (n : Nat) (as : List Val) (bh : Val → Nat × Base), 1 ≤ n →
    ∀ o, outcomesP {} counterMaskModel (env ord (finBehaved bh)) (parTraverseNIO n as FL.body.id) o →
      (∃ oc, o.summary = .done oc) → allFinished as o.out

end CatsEffectInLean.Props.Phase8.ParTraverseFinalizers
