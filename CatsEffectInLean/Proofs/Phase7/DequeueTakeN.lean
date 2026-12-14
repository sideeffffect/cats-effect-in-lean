import CatsEffectInLean.Proofs.Phase7.DequeueDefs

/-!
# A canceled `tryTake*N` loses elements: `noLoss` refuted (CE-0121)

`Props.Phase7.Dequeue.dqNoLoss` and `pqNoLoss` are false. Witness (the same for `Dequeue.bounded(10)`
and `PQueue.bounded(10)`): one fiber runs `tryOffer(1)`, `tryOffer(2)`, `tryTakeN(Some(2))`, each in
`uncancelable(poll => poll(op).map(record))`; the root cancels it at once (plan `[(0, 0)]`), then
drains. Schedule `takeNCs`: two preemptions put the cancel between the two `tryTake` steps of the
loop.

`Dequeue#tryTakeFrontN` / `tryTakeBackN` call `_tryTakeN` (`Dequeue.scala:359-377`) and
`PQueue#tryTakeN` calls `QueueSource.tryTakeN` (`QueueSource.scala:61-77`, `PQueue.scala:233-234`):
`tryTake flatMap { case Some(a) => loop(i + 1, limit, a :: acc) ... }`, no mask. After the first
step took an element, the fiber is canceled inside `poll`: the accumulator is dropped, the element
is not in the queue, and no record has it. The run ends `Succeeded`. Fuel 3000; the kernel
evaluates it.
-/

namespace CatsEffectInLean.Proofs.Phase7

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.Dequeue
open CatsEffectInLean.Proofs.Phase7.Dequeue

/-- The witness script: two offers, then a batch take of two. -/
def takeNScripts : List (List Op) :=
  [[.op (.tryOffer false (.nat 1)), .op (.tryOffer false (.nat 2)), .op (.tryTakeN false 2)]]

/-- The witness schedule: `pick 0` steps with two preemptions. -/
def takeNCs : List PChoice :=
  List.replicate 5 (.pick 0) ++ [.preempt] ++ List.replicate 21 (.pick 0) ++ [.preempt]

set_option maxRecDepth 100000 in
theorem dqNoLoss_refuted : ¬ dqNoLoss :=
  noLoss_breaks le 0 DqKind (.dq 10) takeNScripts [(0, 0)] takeNCs (.inl ⟨10, rfl⟩) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem pqNoLoss_refuted : ¬ pqNoLoss := fun H =>
  noLoss_breaks le 0 PqKind (.pq 10) takeNScripts [(0, 0)] takeNCs (.inl ⟨10, rfl⟩) (by decide +kernel) (H le)

end CatsEffectInLean.Proofs.Phase7
