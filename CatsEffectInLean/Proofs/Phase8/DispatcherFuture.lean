import CatsEffectInLean.Props.Phase8.DispatcherFuture
import CatsEffectInLean.Proofs.Phase7.DispatcherRuns.R29
import CatsEffectInLean.Proofs.Phase7.DispatcherRuns.R30
import CatsEffectInLean.Proofs.Phase7.DispatcherRuns.R31
import CatsEffectInLean.Proofs.Phase7.DispatcherRuns.R35

/-!
# CE-0147: the result `Future` of a canceled `Dispatcher` effect never completes

Heavy module (decision 55): it checks the last chunk of the kernel runs R29, R30, R31 and R35 of
`Proofs/Phase7/DispatcherRuns` again (about 2 min and 5.6 GB each) with the observation
`futFailed` of `Props/Phase8/DispatcherFuture.lean`.

* **Refutation** (run R29, Cats Effect v3.7.1, `parallel(await = true)`, one task `sleep(1)`,
  FIFO schedule `[]`, 389 micro-steps): the root is done `Succeeded(())`, the task was canceled
  (status 3), and its result promise is still empty (`pair (bool false) none`): the `Future` never
  completes.
* **Fixed twin 33** (run R35, same input and schedule, 393 micro-steps): the `promisory` fails the
  promise on cancel (`Std/Dispatcher.lean`, `DL.promBodyF`); the conclusion holds (the promise
  holds `left (err cancelExErr)`).
* **Wrong functions**: variant 5 (the cancel action raises, R30) and variant 7 (the cancel action
  drops, R31): the task is not canceled, the future succeeds: the conclusion is false.
-/

namespace CatsEffectInLean.Proofs.Phase8.DispatcherFuture

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.Dispatcher
open CatsEffectInLean.Props.Phase8.DispatcherFuture
open CatsEffectInLean.Proofs.Phase7.DispatcherCommon

theorem hyp_xcan (n : Nat) (hn : 1 ≤ n) : Hyp id n xcan u :=
  hyp_of xcan n hn (by decide +kernel) (by decide) (by decide) rfl rfl

/-- R29, last chunk: the result promise of task 0 is empty. -/
theorem r29_last :
    futFailed (runSchedStateP {} counterMaskModel (env id xcan u) 90 ((([].drop 106).drop 96).drop 97)
      CatsEffectInLean.Proofs.Phase7.DispatcherRuns.R29.S3) 0 = false := by
  decide +kernel

/-- **CE-0147**, the kernel fact: `parallel(await = true)`, the task started and was canceled,
the root is done, the task's `Future` is not completed. -/
theorem ce0147_future_pending :
    (run id true true 1 .unit xcan u 389 [] 0).halt = some (.done (.succeeded .unit)) ∧
    status (run id true true 1 .unit xcan u 389 [] 0) 0 = 3 ∧
    futFailed (run id true true 1 .unit xcan u 389 [] 0) 0 = false := by
  have h := CatsEffectInLean.Proofs.Phase7.DispatcherRuns.R29.obs
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, h.2, ?_⟩
  rw [CatsEffectInLean.Proofs.Phase7.DispatcherRuns.R29.eq_fin]; exact r29_last

theorem dispCanceledFutureFails_refuted : ¬ dispCanceledFutureFails := by
  intro hs
  obtain ⟨hh, _, hf⟩ := ce0147_future_pending
  have := hs u id true 1 .unit [1] (by decide) (hyp_xcan 1 (by decide)) 389 [] _ hh 0 (by decide)
  exact absurd (this.symm.trans hf) (by decide)

/-- R35 (fixed twin 33), last chunk: the result promise of task 0 failed. -/
theorem r35_last :
    futFailed (runSchedStateP {} counterMaskModel (env id xcan u) 90 ((([].drop 106).drop 97).drop 100)
      CatsEffectInLean.Proofs.Phase7.DispatcherRuns.R35.S3) 0 = true := by
  decide +kernel

/-- Fixed twin 33 meets the conclusion on the refuting input and schedule (and the root is
done, so the statement is not vacuous there). -/
theorem twin33_future_failed :
    (run id true true 1 .unit xcan u 393 [] 33).halt = some (.done (.succeeded .unit)) ∧
    status (run id true true 1 .unit xcan u 393 [] 33) 0 = 3 ∧
    futFailed (run id true true 1 .unit xcan u 393 [] 33) 0 = true := by
  have h := CatsEffectInLean.Proofs.Phase7.DispatcherRuns.R35.obs
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, h.2, ?_⟩
  rw [CatsEffectInLean.Proofs.Phase7.DispatcherRuns.R35.eq_fin]; exact r35_last

/-- R30 (variant 5, the cancel action raises), last chunk: the task's future did not fail. -/
theorem r30_last :
    futFailed (runSchedStateP {} counterMaskModel (env id xcan u) 5 ((([].drop 106).drop 96).drop 97)
      CatsEffectInLean.Proofs.Phase7.DispatcherRuns.R30.S3) 0 = false := by
  decide +kernel

/-- Wrong function: variant 5 breaks the statement. -/
theorem canceledFuture_v5 : ¬ dispCanceledFutureFailsV 5 := by
  intro hs
  have h := CatsEffectInLean.Proofs.Phase7.DispatcherRuns.R30.obs
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have := hs u id true 1 .unit [1] (by decide) (hyp_xcan 1 (by decide)) 304 [] _ h.1 0 (by decide)
  change futFailed (run id true true 1 .unit xcan u 304 [] 5) 0 = true at this
  rw [CatsEffectInLean.Proofs.Phase7.DispatcherRuns.R30.eq_fin, r30_last] at this
  exact absurd this (by decide)

/-- R31 (variant 7, the cancel action drops), last chunk: the task's future did not fail. -/
theorem r31_last :
    futFailed (runSchedStateP {} counterMaskModel (env id xcan u) 5 ((([].drop 106).drop 96).drop 98)
      CatsEffectInLean.Proofs.Phase7.DispatcherRuns.R31.S3) 0 = false := by
  decide +kernel

/-- Wrong function: variant 7 breaks the statement. -/
theorem canceledFuture_v7 : ¬ dispCanceledFutureFailsV 7 := by
  intro hs
  have h := CatsEffectInLean.Proofs.Phase7.DispatcherRuns.R31.obs
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have := hs u id true 1 .unit [1] (by decide) (hyp_xcan 1 (by decide)) 305 [] _ h.1 0 (by decide)
  change futFailed (run id true true 1 .unit xcan u 305 [] 7) 0 = true at this
  rw [CatsEffectInLean.Proofs.Phase7.DispatcherRuns.R31.eq_fin, r31_last] at this
  exact absurd this (by decide)

end CatsEffectInLean.Proofs.Phase8.DispatcherFuture
