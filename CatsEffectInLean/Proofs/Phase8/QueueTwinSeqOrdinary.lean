import CatsEffectInLean.Proofs.Phase8.QueueTwinSeq

/-!
# Phase 8 batch 8.14, track Q9: `std.Queue.twinSeq.ordinary`

`twinSeq` (statement 6) is false in the model only for scripts with more than `intMax` adds
(`QueueTwinSeq.twinSeq_false_model`). `twinSeqOrdinary` is statement 6 for scripts with at most
`intMax` adds (`offer`, `tryOffer`), every other quantifier unchanged (review batch 33, N1;
`AGENTS.md` section 6).

Proof, for each twin pair `(a, b)` and each direction:

* every run of side `a` meets `QQ` (`concQQ`, `asyncQQ`: the coupling proofs of tracks Q6, Q7);
* side `b` has a halting run that meets `QQ` (`concProgress`, `asyncProgress`, track Q8);
* the two sides have the same spec (`specRun`): the same rule for the bounded and the dropping
  pair, and `block intMax` = `unbounded` for at most `intMax` adds
  (`QueueSpecSteps.specRun_block_eq_unbounded`);
* `QQ` fixes the summary, and through the strict reading `evs` also the trace itself
  (`QueueSpecSteps.evs_inj`, no spec tag is `8`). This is the out lemma that track Q8 named.
-/

namespace CatsEffectInLean.Proofs.Phase8.QueueTwinSeqOrdinary

open CatsEffectInLean.Proofs.Phase8.QueueHI (qHI)

open CatsEffectInLean.Model CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Proofs.Phase8.QueueSpecSteps
open CatsEffectInLean.Proofs.Phase8.QueueConcCore (QQ)
open CatsEffectInLean.Proofs.Phase8.QueueConcSpec (concQQ)
open CatsEffectInLean.Proofs.Phase8.QueueAsyncSpec (asyncQQ)
open CatsEffectInLean.Proofs.Phase8.QueueTwinSeq (concProgress asyncProgress)
open CatsEffectInLean.Std
open CatsEffectInLean.Std.QueueFactory (QKind)

set_option autoImplicit false

/-- Two observations that meet `QQ` for the same spec have the same summary and the same trace. -/
theorem same_of_qq {r r' : Rule} {s : List Op} {o o' : Obs} (h : QQ (specRun r [] s) o) (h' : QQ (specRun r' [] s) o')
    (he : specRun r [] s = specRun r' [] s) : o'.summary = o.summary ∧ o'.out = o.out := by
  refine ⟨by rw [h'.2, h.2, he], ?_⟩
  have e1 : evs o'.out = evs o.out := by rw [h'.1, h.1, he]
  refine evs_inj e1 ?_
  rw [h'.1]
  intro e he'
  exact Nat.ne_of_lt (specRun_tag_lt r' s [] e he')

/-- `SameResults a b s` from `QQ` on every run of `a`, a run of `b` with `QQ`, and equal specs. -/
theorem sameResults_of {a b : QKind} {s : List Op}
    (ha : ∀ o, runs a [s] [] (.join [0]) o → QQ (specRun (ruleOf a) [] s) o)
    (hb : ∃ o', runs b [s] [] (.join [0]) o' ∧ QQ (specRun (ruleOf b) [] s) o')
    (he : specRun (ruleOf a) [] s = specRun (ruleOf b) [] s) : SameResults a b s := by
  intro o ho
  obtain ⟨o', ho', hq'⟩ := hb
  obtain ⟨h1, h2⟩ := same_of_qq (ha o ho) hq' he
  exact ⟨o', ho', h1, h2⟩

/-- **`std.Queue.twinSeq.ordinary`.** For every cap `2 ≤ cap < asyncLimit`, every twin pair
(`boundedForConcurrent`/`bounded`, `droppingForConcurrent`/`dropping`,
`unboundedForConcurrent`/`unbounded`) and every script with at most `intMax` adds, each run of
one side has a run of the other side with the same summary and the same trace. -/
theorem twinSeqOrdinary_proven : twinSeqOrdinary := by
  intro cap h2 hlim p hp s hs
  simp only [twinPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  have hc1 : 1 ≤ cap := by omega
  rcases hp with rfl | rfl | rfl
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
  · have hck : ConcAny .unboundedConc := .inl (.inr (.inl rfl))
    have hak : AsyncAny .unbounded := .inl (.inr rfl)
    have he : specRun (ruleOf .unboundedConc) [] s = specRun (ruleOf .unbounded) [] s :=
      specRun_block_eq_unbounded QueueFactory.intMax s [] (by simpa using hs)
    exact ⟨sameResults_of (concQQ _ s hck) (asyncProgress _ s hak) he,
      sameResults_of (asyncQQ _ s hak) (concProgress _ s hck) he.symm⟩

end CatsEffectInLean.Proofs.Phase8.QueueTwinSeqOrdinary
