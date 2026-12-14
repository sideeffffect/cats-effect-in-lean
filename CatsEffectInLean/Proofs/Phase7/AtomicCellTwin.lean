import CatsEffectInLean.Proofs.Phase7.AtomicCellDefs
import CatsEffectInLean.Proofs.Phase7.AtomicCellTwinCert
import CatsEffectInLean.Proofs.Lemmas.CertP

/-!
# `AtomicCell`: one-sided wrong function of `acTwin` (Phase 7, track A; review batch 19, C2)

`acTwin` (`Props/Phase7/AtomicCell.lean`) says that `AsyncImpl` (`k = 0`) and `ConcurrentImpl`
(`k = 1`) have the same halts and traces. A wrong function that breaks both sides in the same way
meets it (every battery variant does); the companions `acSeqSpec`, `acNoLostUpdate`,
`acExclusive` reject those. Here a wrong function that breaks one side only: variant
`oneSided + vcode 0 2` (`Std/AtomicCell.lean`), where `ConcurrentImpl.get` drops (answers `()`)
and `AsyncImpl` runs Cats Effect code.

Input: user code `u0` (no user function), `of(5)`, no fiber, no act: the root reads the cell
with `get` and then runs `evalUpdate(id)`.

* `AsyncImpl` side: one kernel run halts `Succeeded(5)` (`side0`).
* `ConcurrentImpl` side: the negation needs every fuel and every `PChoice` list. A certificate of
  the closed state set (`Proofs/Lemmas/CertP.lean`; 559 states, generator
  `tools/CertGen/AtomicCellTwin.lean`) gives every observation of every run; none has the summary
  `Succeeded(5)` (`cert_obs`). So no halt of the `ConcurrentImpl` side is `Succeeded(5)`.

Kernel runs (`decide +kernel`); lean_lib `HeavyProofs` (decision 69).
-/

namespace CatsEffectInLean.Proofs.Phase7.AtomicCellTwin

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.AtomicCell
open CatsEffectInLean.Proofs.Phase7.AtomicCellDefs
open CatsEffectInLean.Proofs.Lemmas.CertP
open CatsEffectInLean.Std.AtomicCell (oneSided vcode)

/-- `ConcurrentImpl.get` drops (answers `()`); `AsyncImpl` is Cats Effect code. -/
def twinV : Nat := oneSided + vcode 0 2

/-- The `ConcurrentImpl` side of the input. -/
def p1 : IO := prog 1 0 (.nat 5) [] [] twinV

/-- The tree instructions of the certificate. -/
def instrs : List (Option PChoice) := AtomicCellTwinCert.instrs.map decodeInstr

/-- The summary of the `AsyncImpl` side. -/
def h0 : Summary := .done (.succeeded (.nat 5))

set_option maxRecDepth 100000 in
/-- The `AsyncImpl` side halts `Succeeded(5)`. -/
theorem side0 : (runOn (envU u0) (prog 0 0 (.nat 5) [] [] twinV) 400 []).halt = some h0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The certificate is a closed state set of the `ConcurrentImpl` side. -/
theorem cert_exact :
    certExact {} counterMaskModel (envU u0) p1 instrs AtomicCellTwinCert.succ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- No observation of the `ConcurrentImpl` side has the summary `Succeeded(5)` (and there is one
observation, `Succeeded(())`: the run is not vacuous). -/
theorem cert_obs :
    ((certObs {} counterMaskModel (envU u0) p1 instrs).all fun o => !(o.summary == h0)) &&
      (certObs {} counterMaskModel (envU u0) p1 instrs).any
        (fun o => o.summary == .done (.succeeded .unit)) = true := by
  decide +kernel

/-- A halted state with a result summary has that observation. -/
theorem obs_of_halt {M : Type} {s : Sched M} {h : Summary} (hh : s.halt = some h)
    (hr : h.isResult = true) :
    s.obs = some
      { summary := h, out := s.liveHeap.out, refs := s.liveHeap.refs, reports := reportsOf s.liveHeap.trace } := by
  simp only [Sched.obs, hh, hr, ite_true]

/-- The one-sided wrong function breaks `acTwin` (direction `AsyncImpl` → `ConcurrentImpl`). -/
theorem twin_oneSided : ¬ acTwinV twinV := by
  rintro ⟨h01, -⟩
  obtain ⟨fuel', cs', hh, -⟩ := h01 u0 userOK_u0 0 (.nat 5) [] [] 400 [] h0 side0
  have ho : outcomesP {} counterMaskModel (envU u0) p1 _ := ⟨fuel', cs', obs_of_halt hh rfl⟩
  have hm := (outcomesP_iff_of_cert {} counterMaskModel (envU u0) cert_exact _).mp ho
  have hc := cert_obs
  simp only [Bool.and_eq_true, List.all_eq_true] at hc
  have := hc.1 _ hm
  simp at this

end CatsEffectInLean.Proofs.Phase7.AtomicCellTwin
