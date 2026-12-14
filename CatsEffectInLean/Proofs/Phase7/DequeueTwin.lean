import CatsEffectInLean.Proofs.Phase7.DequeueTwinCert
import CatsEffectInLean.Proofs.Lemmas.CertP
import CatsEffectInLean.Props.Phase7.Dequeue

/-!
# `Dequeue`/`Queue` twins: one-sided wrong function of `dqQueueTwin` (Phase 7, track D; review batch 20, C3)

`dqQueueTwin = DqQueueTwinV 0` (`Props/Phase7/Dequeue.lean`) says that `Dequeue.bounded(cap)` and
`Queue.boundedForConcurrent(cap)` (and the unbounded pair) have the same halts and traces on every
one-fiber script of the `Queue` methods, both directions. A wrong function that breaks both sides
in the same way meets it; the companion `dqSeqSpec` (decision 63 battery, 58 rows) rejects those.
Here a wrong function that breaks the dequeue side only: variant `vcode 2 2` of
`Std/Dequeue.lean`, where `tryOfferBack` drops (answers `false`, does nothing). The track Q queue
runs Cats Effect code (`newIO` ignores the variant for a queue).

Input: `cap = 1`, script `[tryOffer(1)]`, mode `join [0]`, direction queue → dequeue.

* Queue side: one kernel run (fuel 3000, FIFO schedule) stops with a trace that records
  `tryOffer(1) = true` and drains `1`.
* Dequeue side: the negation needs every fuel and every `PChoice` list. A certificate of the closed
  state set (`Proofs/Lemmas/CertP.lean`; 1,085 states, generator `tools/CertGen/DequeueTwin.lean`)
  gives every observation of every run; none has the summary and trace of the queue run
  (`twin_check`). It also has an observation `Succeeded(())`, so the check is not vacuous.

Kernel runs (`decide +kernel`); lean_lib `HeavyProofs` (decision 69).
-/

namespace CatsEffectInLean.Proofs.Phase7.DequeueTwin

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.Dequeue
open CatsEffectInLean.Proofs.Lemmas.CertP

/-- `tryOfferBack` drops on the dequeue side; the queue is Cats Effect code. -/
def twinV : Nat := CatsEffectInLean.Std.Dequeue.vcode 2 2

/-- The script. -/
def twinS : List Op := [.op (.tryOffer false (.nat 1))]

/-- The environment of the harness. -/
abbrev hE : UserEnv := henv CatsEffectInLean.Std.PQueue.natLe

/-- The dequeue side of the input. -/
def pD : IO := rootIO (.dq 1) twinV [twinS] [] (.join [0])

/-- The queue side of the input. -/
def pQ : IO := rootIO (.q (.boundedConc 1)) twinV [twinS] [] (.join [0])

/-- The tree instructions of the certificate. -/
def instrs : List (Option PChoice) := DequeueTwinCert.instrs.map decodeInstr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk_0 : certChunk {} counterMaskModel hE pD instrs DequeueTwinCert.succ 0 220 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk_1 : certChunk {} counterMaskModel hE pD instrs DequeueTwinCert.succ 220 220 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk_2 : certChunk {} counterMaskModel hE pD instrs DequeueTwinCert.succ 440 220 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk_3 : certChunk {} counterMaskModel hE pD instrs DequeueTwinCert.succ 660 220 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk_4 : certChunk {} counterMaskModel hE pD instrs DequeueTwinCert.succ 880 220 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The certificate has at most 1,100 states (so the five chunks cover it). -/
theorem succ_length : DequeueTwinCert.succ.length ≤ 1100 := by
  decide +kernel

/-- The certificate is a closed state set of the dequeue side. -/
theorem cert_exact : certExact {} counterMaskModel hE pD instrs DequeueTwinCert.succ = true :=
  certExact_of_edgesUpTo _ _ _
    (edgesUpTo_chunk _ _ _ (edgesUpTo_chunk _ _ _ (edgesUpTo_chunk _ _ _ (edgesUpTo_chunk _ _ _
      (edgesUpTo_chunk _ _ _ (edgesUpTo_zero _ _ _ chunk_0) chunk_0) chunk_1) chunk_2) chunk_3) chunk_4)
    succ_length

/-- The queue run, and no observation of the dequeue side with its summary and trace (and one
observation `Succeeded(())` of the dequeue side: the check is not vacuous). -/
def twinCheck : Bool :=
  match runObsP {} counterMaskModel hE 3000 [] pQ with
  | some o =>
    ((certObs {} counterMaskModel hE pD instrs).all fun o' =>
        !decide (o'.summary = o.summary ∧ o'.out = o.out)) &&
      (certObs {} counterMaskModel hE pD instrs).any (fun o' => o'.summary == .done (.succeeded .unit))
  | none => false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem twin_check : twinCheck = true := by
  decide +kernel

/-- The one-sided wrong function breaks `DqQueueTwinV` (direction queue → dequeue). -/
theorem twin_oneSided : ¬ DqQueueTwinV twinV := by
  intro H
  have hp : (Tgt.dq 1, Tgt.q (.boundedConc 1)) ∈ twinPairs 1 := by simp [twinPairs]
  have hs : ∀ op ∈ twinS, QueueOp op := by simp [twinS, QueueOp]
  obtain ⟨-, h21⟩ := H 1 (Nat.le_refl 1) _ hp twinS hs
  have hc := twin_check
  unfold twinCheck at hc
  split at hc
  · next o ho =>
    obtain ⟨o', ho', hsum, hout⟩ := h21 o ⟨3000, [], ho⟩
    have hm := (outcomesP_iff_of_cert {} counterMaskModel hE cert_exact o').mp ho'
    simp only [Bool.and_eq_true, List.all_eq_true] at hc
    have := hc.1 o' hm
    simp_all
  · cases hc

end CatsEffectInLean.Proofs.Phase7.DequeueTwin
