import CatsEffectInLean.Proofs.Phase8.QueueTwinSeqOrdinary

/-!
# Phase 8 batch 8.15, track Q10: `std.Queue.twinSeq.finite`

Review batch 34 N1: the proof of `twinSeqOrdinary` needs the bound on adds only for the unbounded
pair. For the bounded pair and the dropping pair both sides have the same rule (`ruleOf`), so the
specs are equal for every script. `twinSeqFinite` states statement 6 for these two pairs with no
bound on adds (all caps `2 ≤ cap < asyncLimit`, all scripts, all schedules, both directions).

Proof: the same as the first two cases of `twinSeqOrdinary_proven` (`sameResults_of` with
`concQQ`/`asyncQQ` for every run of one side, `concProgress`/`asyncProgress` for a run of the other
side, equal specs by the equal rules).
-/

namespace CatsEffectInLean.Proofs.Phase8.QueueTwinSeqFinite

open CatsEffectInLean.Model CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Proofs.Phase8.QueueSpecSteps
open CatsEffectInLean.Proofs.Phase8.QueueConcSpec (concQQ)
open CatsEffectInLean.Proofs.Phase8.QueueAsyncSpec (asyncQQ)
open CatsEffectInLean.Proofs.Phase8.QueueTwinSeq (concProgress asyncProgress)
open CatsEffectInLean.Proofs.Phase8.QueueTwinSeqOrdinary (sameResults_of)
open CatsEffectInLean.Std
open CatsEffectInLean.Std.QueueFactory (QKind)

set_option autoImplicit false

/-- **`std.Queue.twinSeq.finite`.** For every cap `2 ≤ cap < asyncLimit`, the pairs
(`boundedForConcurrent(cap)`, `bounded(cap)`) and (`droppingForConcurrent(cap)`, `dropping(cap)`)
and every script (no bound on adds), each run of one side has a run of the other side with the
same summary and the same trace, in both directions. -/
theorem twinSeqFinite_proven : twinSeqFinite := by
  intro cap h2 hlim p hp s
  simp only [twinPairsFinite, List.mem_cons, List.not_mem_nil, or_false] at hp
  have hc1 : 1 ≤ cap := by omega
  rcases hp with rfl | rfl
  · have hck : ConcAny (.boundedConc cap) := .inl (.inl ⟨cap, hc1, rfl⟩)
    have hak : AsyncAny (.bounded cap) := .inl (.inl ⟨cap, by omega, hlim, rfl⟩)
    have hr : ruleOf (.bounded cap) = .block cap := by simp [ruleOf]; omega
    have he : specRun (ruleOf (.boundedConc cap)) [] s = specRun (ruleOf (.bounded cap)) [] s := by
      rw [hr]; rfl
    exact ⟨sameResults_of (concQQ _ s hck) (asyncProgress _ s hak) he,
      sameResults_of (asyncQQ _ s hak) (concProgress _ s hck) he.symm⟩
  · have hck : ConcAny (.droppingConc cap) := .inr ⟨cap, hc1, .inl rfl⟩
    have hak : AsyncAny (.dropping cap) := .inr ⟨cap, by omega, hlim, rfl⟩
    have he : specRun (ruleOf (.droppingConc cap)) [] s = specRun (ruleOf (.dropping cap)) [] s := rfl
    exact ⟨sameResults_of (concQQ _ s hck) (asyncProgress _ s hak) he,
      sameResults_of (asyncQQ _ s hak) (concProgress _ s hck) he.symm⟩

end CatsEffectInLean.Proofs.Phase8.QueueTwinSeqFinite
