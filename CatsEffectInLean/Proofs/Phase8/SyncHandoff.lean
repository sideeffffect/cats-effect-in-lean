import CatsEffectInLean.Proofs.Phase8.SyncHandoffA
import CatsEffectInLean.Proofs.Phase8.SyncHandoffB

/-!
# `std.Queue.Synchronous.tryHandoff`: proven for every element (Phase 8 batch 8.2, track P)

The registered statement `Props.Phase7.Queue.syncHandoff` (unchanged): for **every** element `x`
and every fuel, with the FIFO replay schedule `[]`,

* run A (`handoffRoot x`: fiber 0 `offer x`, fiber 1 `tryTake`): `tryTake` returns `Some(x)`,
  both joins are `Succeeded(())`, the root is `Succeeded(())`;
* run B (`handoffOfferRoot x`: fiber 0 `take`, fiber 1 `tryOffer x`): `tryOffer` returns
  `true`, the taker gets `x`, both joins and the root succeed.

Cats Effect v3.7.1: `Queue.synchronous` (`std/shared/src/main/scala/cats/effect/std/Queue.scala:139-148`),
`SynchronousQueue#tryTake` / `tryOffer` hand the element to a waiting partner
(`Queue.scala:274-290`, `:347-353`).

Proof. The run of each program is one path (schedule `[]`, no user code). The modules
`SyncHandoffA` (65 scheduler steps) and `SyncHandoffB` (75 steps) state each intermediate state
with `x` free and prove every step with the kernel (`step_norm`, `SyncHandoffTactic`). The chain
lemma `obs_of_chain` covers every fuel: before the last state no state is halted, so `runObsP`
gives `none`; from the last state on, the state does not change (`run_halted`).
-/

namespace CatsEffectInLean.Proofs.Phase8.SyncHandoff

open CatsEffectInLean.Model CatsEffectInLean.Props.Phase7.Queue

theorem syncHandoff_proven : syncHandoff := by
  intro x fuel
  refine ⟨fun o h => ?_, fun o h => ?_⟩
  · obtain ⟨hs, hout⟩ := SyncHandoffA.obs x fuel o h
    rw [hout, hs]
    simp [SyncHandoffA.out, events, evTryTook, evJoined]
  · obtain ⟨hs, hout⟩ := SyncHandoffB.obs x fuel o h
    rw [hout, hs]
    simp [SyncHandoffB.out, events, evTryOffered, evTook, evJoined]

end CatsEffectInLean.Proofs.Phase8.SyncHandoff
