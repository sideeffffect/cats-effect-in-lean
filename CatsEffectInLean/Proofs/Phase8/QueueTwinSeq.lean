import CatsEffectInLean.Proofs.Phase8.QueueProg
import CatsEffectInLean.Proofs.Phase8.QueueAsyncSpec

/-!
# Phase 8, track Q8: progress for every queue kind, and the unbounded twin pair

* `concProgress`, `asyncProgress`: for every kind of the `Concurrent` family (`ConcAny`) and of the
  `Async` family (`AsyncAny`) and every script, the start-one-child-then-join harness
  (`runs k [s] [] (.join [0])`) has a run that halts, and its observation meets the sequential
  specification (`QQ`). This is the progress lemma that `std.Queue.twinSeq` needs
  (review batch 24, N3): `SameResults` asks for a run of the other side.
* `twinSeq_false_model`: in the model, statement 6 (`twinSeq`) is false. The pair
  (`unboundedForConcurrent`, `unbounded`) has the rules `block intMax` and `unbounded`
  (`Queue.scala:101-103`: `boundedForConcurrent(Int.MaxValue)`; `:105-106`:
  `UnboundedAsyncQueue`). A script of `intMax + 1` offers blocks on the `Concurrent` side and
  ends on the `Async` side. The proof never evaluates `intMax`: the script is
  `List.replicate (intMax + 1) (.offer .unit)` and the spec lemmas go by induction.

The registry row stays `open`: a refutation needs a Scala reproducer, and that needs about 2^31
queue cells (review batch 25, N2; above the 20 GB memory rule).
-/

namespace CatsEffectInLean.Proofs.Phase8.QueueTwinSeq

open CatsEffectInLean.Proofs.Phase8.QueueHI (qHI)

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Proofs.Phase8.QueueConcCore CatsEffectInLean.Proofs.Phase8.QueueConcChild
open CatsEffectInLean.Proofs.Phase8.QueueConcSpec CatsEffectInLean.Proofs.Phase8.QueueAsyncSpec
open CatsEffectInLean.Proofs.Phase8.QueueProg
open CatsEffectInLean.Proofs.Phase8.QueueDecA (DecA DecU decA_bObjId decU_uObjId)
open CatsEffectInLean.Proofs.Phase8.QueueDec (DecQ DecS decQ_objId decS_syncObjId)
open CatsEffectInLean.Proofs.Phase8.QueueFam3 CatsEffectInLean.Proofs.Phase8.QueueAsyncFam
open CatsEffectInLean.Std CatsEffectInLean.Std.QueueFactory

set_option autoImplicit false
set_option maxRecDepth 20000

/-! ## Progress for every kind -/

/-- **Progress, `Concurrent`.** Every kind and script has a halting run of the harness, with the
events and the summary of the sequential specification. -/
theorem concProgress (k : QKind) (s : List Op) (hk : ConcAny k) :
    ∃ ob, runs k [s] [] (.join [0]) ob ∧ QQ (specRun (ruleOf k) [] s) ob := by
  show ∃ ob, outcomesP {} cmm qHI.env _ ob ∧ _
  rcases hk with (⟨cap, hcap, rfl⟩ | rfl | rfl) | ⟨cap, hcap, rfl | rfl⟩
  · have hc : ¬ (QueueConcurrent.Kind.bounded == QueueConcurrent.Kind.bounded && cap == 0) = true := by
      simp; omega
    exact exists_run_of_child (childA _ .bounded cap (decQ_objId .bounded cap 0) s hcap) _
      (fun _ _ h => h) (dispA _ _ _ (decQ_objId .bounded cap 0) hcap) trivial
      (root_init_boundedConc_A0 cap hc s)
  · have h1 : 1 ≤ QueueFactory.intMax := by simp [QueueFactory.intMax]
    exact exists_run_of_child
      (childA _ .bounded QueueFactory.intMax (decQ_objId .bounded QueueFactory.intMax 0) s h1) _
      (fun _ _ h => h) (dispA _ _ _ (decQ_objId .bounded QueueFactory.intMax 0) h1) trivial
      (root_init_unboundedConc_A0 s)
  · exact exists_run_of_child (childS _ (decS_syncObjId 0) s) _
      (fun _ _ h => h) (dispS _ (decS_syncObjId 0)) rfl (root_init_synchronous_A0 s)
  · exact exists_run_of_child (childA _ .dropping cap (decQ_objId .dropping cap 0) s hcap) _
      (fun _ _ h => h) (dispA _ _ _ (decQ_objId .dropping cap 0) hcap) trivial
      (root_init_droppingConc_A0 cap s)
  · exact exists_run_of_child (childA _ .circular cap (decQ_objId .circular cap 0) s hcap) _
      (fun _ _ h => h) (dispA _ _ _ (decQ_objId .circular cap 0) hcap) trivial
      (root_init_circular_A0 cap s)

/-- **Progress, `Async`.** Every kind and script has a halting run of the harness, with the
events and the summary of the sequential specification. -/
theorem asyncProgress (k : QKind) (s : List Op) (hk : AsyncAny k) :
    ∃ ob, runs k [s] [] (.join [0]) ob ∧ QQ (specRun (ruleOf k) [] s) ob := by
  show ∃ ob, outcomesP {} cmm qHI.env _ ob ∧ _
  rcases hk with (⟨cap, h1, h2, rfl⟩ | rfl) | ⟨cap, h1, h2, rfl⟩
  · have hr : ruleOf (.bounded cap) = ruleB .bounded cap := by
      simp [ruleOf, ruleB]; omega
    have hn1 : ¬ cap ≤ 1 := by omega
    have hc : (decide (1 < cap) && decide (cap < QueueFactory.asyncLimit)) = true := by simp [h1, h2]
    rw [hr]
    exact exists_run_of_child (childB _ .bounded cap (decA_bObjId .bounded cap 0) s) _
      (fun _ _ h => h) (dispB _ _ _ (decA_bObjId .bounded cap 0)) trivial
      (root_init_bounded_A0 cap hn1 hc s)
  · exact exists_run_of_child (childU _ (decU_uObjId 0) s) _
      (fun _ _ h => h) (dispU _ (decU_uObjId 0)) trivial (root_init_unbounded_A0 s)
  · have hn1 : ¬ cap ≤ 1 := by omega
    have hc : (decide (1 < cap) && decide (cap < QueueFactory.asyncLimit)) = true := by simp [h1, h2]
    exact exists_run_of_child (childB _ .dropping cap (decA_bObjId .dropping cap 0) s) _
      (fun _ _ h => h) (dispB _ _ _ (decA_bObjId .dropping cap 0)) trivial
      (root_init_dropping_A0 cap hn1 hc s)

/-! ## The spec of a run of offers -/

/-- With the `block c` rule, more offers than free places block. -/
theorem specRun_block_offers (c : Nat) (x : Val) :
    ∀ (n : Nat) (q : List Val), q.length ≤ c → c < q.length + n →
      (specRun (.block c) q (List.replicate n (.offer x))).2 = true := by
  intro n
  induction n with
  | zero => intro q h0 h; omega
  | succ n ih =>
    intro q h0 h
    rw [List.replicate_succ]
    by_cases hq : q.length < c
    · have e : specOp (.block c) q (.offer x) = some ([(6, 0, x), (0, 0, x)], q ++ [x]) := by
        simp [specOp, hq]
      simp only [specRun, e]
      exact ih (q ++ [x]) (by simp; omega) (by simp; omega)
    · have e : specOp (.block c) q (.offer x) = none := by simp [specOp, hq]
      simp only [specRun, e]

/-- With the `unbounded` rule, offers never block. -/
theorem specRun_unbounded_offers (x : Val) :
    ∀ (n : Nat) (q : List Val), (specRun .unbounded q (List.replicate n (.offer x))).2 = false := by
  intro n
  induction n with
  | zero => intro q; rfl
  | succ n ih =>
    intro q
    rw [List.replicate_succ]
    have e : specOp .unbounded q (.offer x) = some ([(6, 0, x), (0, 0, x)], q ++ [x]) := rfl
    simp only [specRun, e]
    exact ih (q ++ [x])

/-! ## Statement 6 is false in the model -/

/-- **`twinSeq` is false in the model.** For the pair (`unboundedForConcurrent`, `unbounded`) and
the script of `intMax + 1` offers: the `Concurrent` side has a halting run that is `blocked`
(progress and `Concurrent.seqSpec`), and every run of the `Async` side ends `done`
(`Async.seqSpec`). So the `Concurrent` result has no `Async` twin. -/
theorem twinSeq_false_model : ¬ twinSeq := by
  intro h
  let s : List Op := List.replicate (QueueFactory.intMax + 1) (.offer .unit)
  have hmem : ((QKind.unboundedConc, QKind.unbounded) : QKind × QKind) ∈ twinPairs 2 := by
    simp [twinPairs]
  have hlim : 2 < asyncLimit := by simp [asyncLimit]
  have hpair := (h 2 (Nat.le_refl 2) hlim _ hmem s).1
  obtain ⟨ob, hrun, hq⟩ := concProgress .unboundedConc s (.inl (.inr (.inl rfl)))
  have hbl : (specRun (ruleOf .unboundedConc) [] s).2 = true :=
    specRun_block_offers QueueFactory.intMax .unit _ [] (by simp) (by simp)
  have hsum : ob.summary = .blocked := by rw [hq.2, hbl]; rfl
  obtain ⟨ob', hrun', hsum', _⟩ := hpair ob hrun
  have hspec := (asyncSeqSpec_proven .unbounded s (.inl (.inr rfl)) ob' hrun').2
  have hnb : (specRun (ruleOf .unbounded) [] s).2 = false :=
    specRun_unbounded_offers .unit _ []
  rw [hnb] at hspec
  rw [hsum', hsum] at hspec
  cases hspec

end CatsEffectInLean.Proofs.Phase8.QueueTwinSeq
