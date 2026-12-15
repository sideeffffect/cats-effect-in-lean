import CatsEffectInLean.Proofs.Phase8.FamChain

/-!
# What transparency gives: frames of paused fibers (track Q5, batch 8.10)

The coupling invariant of the two-fiber Queue harness (raw note
`2026-12-15-phase8-track-q4-notes.md`, gap item 2) keeps a fiber that does not run as a paused
entry in the fiber table: the entry of a family state `F w`, with the resume tag of the pause.
This module proves the facts about transparent families (`FamChain.TrC`, `TrR`, `TrP`, `TrA`)
that such an invariant needs:

* the shared part of a family state is the frame (`trC_heap`, `trR_heap`, ...): a step between
  two transparent families changes no shared field, so it cannot break the view of the other
  fiber;
* the entry that a preemption or an auto-yield writes back (`pauseEntry`), and its `run()` at
  any later world: the same family at the new frame (`trC_resume`, `trR_resume`, `trP_resume`,
  `trA_resume`). The world may differ in every shared field; for the child, the callbacks of
  its entry may differ too (the root's `joinReg` pushes one).
-/

namespace CatsEffectInLean.Proofs.Phase8.FamFrame

open CatsEffectInLean.Model
open CatsEffectInLean.Proofs.Phase8.SingleFiber (LState)
open CatsEffectInLean.Proofs.Phase8.FamChain

set_option autoImplicit false

variable {M : Type}

/-- The entry that a preemption (`Sched.preemptRun`) or an auto-yield (`SingleFiber.yieldX`)
writes back for the running state `s`. -/
def pauseEntry (s : LState M) : Fiber M :=
  { s.1.fib with resumeTag := .autoCedeR, resumeIO := some s.2 }

/-- `run()` of an `autoCedeR` entry: the run loop goes on at the stored term. -/
theorem resume_autoCede (cfg : Config) (mm : MaskModel M) (env : UserEnv) (f : Fiber M) (t : IO)
    (h : Heap) (fs : List (Fiber M)) (hr : f.resumeTag = .autoCedeR) (hio : f.resumeIO = some t) :
    resume cfg mm env { fib := f, heap := h, fibers := fs } =
      .continue ⟨{ fib := { f with resumeIO := none }, heap := h, fibers := fs }, t,
        cfg.cancelationCheckThreshold, cfg.autoYieldThreshold, false⟩ := by
  simp [resume, hr, hio, freshLoop, toStep]

/-! ## The child frame -/

theorem trC_eq {F : CFr M → LState M} (hF : TrC F) (w : CFr M) : F w = setC (F w) w := by
  have h := hF.1 w w
  have e : (⟨w.rt, w.cbs, w.fs, ownC w.H w.H⟩ : CFr M) = w := by
    obtain ⟨rt, cbs, fs, H⟩ := w; simp [ownC]
  rw [e] at h
  exact h

theorem trC_fibers {F : CFr M → LState M} (hF : TrC F) (w : CFr M) : (F w).1.fibers = w.fs := by
  rw [trC_eq hF w]; rfl

theorem trC_heap {F : CFr M → LState M} (hF : TrC F) (w : CFr M) : (F w).1.heap = ownC (F w).1.heap w.H := by
  rw [trC_eq hF w]; rfl

/-- The family at a frame with new shared fields, owned fields kept. -/
theorem trC_at {F : CFr M → LState M} (hF : TrC F) (w : CFr M) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb))
    (fs : List (Fiber M)) (H : Heap) :
    F ⟨rt, cbs, fs, ownC w.H H⟩ = setC (F w) ⟨rt, cbs, fs, H⟩ :=
  hF.1 w ⟨rt, cbs, fs, H⟩

/-- `run()` of a paused child at a later world `(h, fs)`, its entry with callbacks `cbs`: the same
family at the frame `(autoCedeR, cbs, fs, h)` (owned fields of `h` as in the family state). -/
theorem trC_resume (cfg : Config) (mm : MaskModel M) (env : UserEnv) {F : CFr M → LState M} (hF : TrC F)
    (w : CFr M) (cbs : List (Nat × OutcomeCb)) (h : Heap) (fs : List (Fiber M))
    (hown : ownC (F w).1.heap h = h) :
    resume cfg mm env { fib := { pauseEntry (F w) with callbacks := cbs }, heap := h, fibers := fs } =
      .continue ⟨(F ⟨.autoCedeR, cbs, fs, ownC w.H h⟩).1, (F ⟨.autoCedeR, cbs, fs, ownC w.H h⟩).2,
        cfg.cancelationCheckThreshold, cfg.autoYieldThreshold, false⟩ := by
  rw [resume_autoCede cfg mm env _ (F w).2 h fs rfl rfl, trC_at hF w]
  have hio := (hF.2 w).1
  simp only [setC, hown]
  congr 3
  simp only [pauseEntry]
  cases e : (F w).1.fib
  simp_all

/-! ## The root frame while the child is live -/

theorem trR_eq {F : RFr M → LState M} (hF : TrR F) (w : RFr M) : F w = setR (F w) w := hF.1 w w

theorem trR_fibers {F : RFr M → LState M} (hF : TrR F) (w : RFr M) : (F w).1.fibers = [w.g, w.c] := by
  rw [trR_eq hF w]; rfl

theorem trR_heap {F : RFr M → LState M} (hF : TrR F) (w : RFr M) : (F w).1.heap = w.H := by
  rw [trR_eq hF w]; rfl

/-- `run()` of the paused root at a later world: the same family at the frame
`(autoCedeR, g, c, h)`. -/
theorem trR_resume (cfg : Config) (mm : MaskModel M) (env : UserEnv) {F : RFr M → LState M} (hF : TrR F)
    (w : RFr M) (h : Heap) (g c : Fiber M) :
    resume cfg mm env { fib := pauseEntry (F w), heap := h, fibers := [g, c] } =
      .continue ⟨(F ⟨.autoCedeR, g, c, h⟩).1, (F ⟨.autoCedeR, g, c, h⟩).2,
        cfg.cancelationCheckThreshold, cfg.autoYieldThreshold, false⟩ := by
  rw [resume_autoCede cfg mm env _ (F w).2 h _ rfl rfl, hF.1 w ⟨.autoCedeR, g, c, h⟩]
  have hio := (hF.2 w).1
  simp only [setR]
  congr 3
  simp only [pauseEntry]
  cases e : (F w).1.fib
  simp_all

/-! ## The root frame after the child is done -/

theorem trP_eq {F : PFr → LState M} (hF : TrP F) (w : PFr) : F w = setP (F w) w := by
  have h := hF.1 w w
  have e : (⟨w.rt, { w.H with ready := w.H.ready }⟩ : PFr) = w := by obtain ⟨rt, H⟩ := w; rfl
  rw [e] at h
  exact h

/-- `run()` of the paused root at a later world that differs only in the ready list. -/
theorem trP_resume (cfg : Config) (mm : MaskModel M) (env : UserEnv) {F : PFr → LState M} (hF : TrP F)
    (w : PFr) (r : List Task) :
    resume cfg mm env { fib := pauseEntry (F w), heap := { (F w).1.heap with ready := r }, fibers := (F w).1.fibers } =
      .continue ⟨(F ⟨.autoCedeR, { w.H with ready := r }⟩).1, (F ⟨.autoCedeR, { w.H with ready := r }⟩).2,
        cfg.cancelationCheckThreshold, cfg.autoYieldThreshold, false⟩ := by
  rw [resume_autoCede cfg mm env _ (F w).2 _ _ rfl rfl]
  have h := hF.1 w ⟨.autoCedeR, { w.H with ready := r }⟩
  simp only at h
  rw [h]
  have hio := (hF.2 w).1
  simp only [setP]
  congr 3
  simp only [pauseEntry]
  cases e : (F w).1.fib
  simp_all

/-! ## The root frame before the child exists -/

theorem trA_eq {F : AFr M → LState M} (hF : TrA F) (w : AFr M) : F w = setA (F w) w := hF.1 w w

/-- `run()` of the paused root at a later world that differs only in the ready list. -/
theorem trA_resume (cfg : Config) (mm : MaskModel M) (env : UserEnv) {F : AFr M → LState M} (hF : TrA F)
    (w : AFr M) (r : List Task) (g : Fiber M) :
    resume cfg mm env { fib := pauseEntry (F w), heap := { (F w).1.heap with ready := r }, fibers := [g] } =
      .continue ⟨({ (F ⟨.autoCedeR, g⟩).1 with heap := { (F w).1.heap with ready := r } }), (F ⟨.autoCedeR, g⟩).2,
        cfg.cancelationCheckThreshold, cfg.autoYieldThreshold, false⟩ := by
  rw [resume_autoCede cfg mm env _ (F w).2 _ _ rfl rfl, hF.1 w ⟨.autoCedeR, g⟩]
  have hio := (hF.2 w).1
  simp only [setA]
  congr 3
  simp only [pauseEntry]
  cases e : (F w).1.fib
  simp_all

end CatsEffectInLean.Proofs.Phase8.FamFrame
