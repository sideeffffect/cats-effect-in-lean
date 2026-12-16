import CatsEffectInLean.Proofs.Phase8.OneChildHarness
import CatsEffectInLean.Proofs.Phase8.QueueSpecSteps
import CatsEffectInLean.Proofs.Phase8.FamFrame

/-!
# The coupling invariant of the two-fiber Queue harness (track Q6, batch 8.11)

`MultiFiber.Spec` for `rootIO k [s] [] (.join [0])`, generic in the queue kind. The kind gives
the child's positions (`ChildI`): a predicate `CP` on child families and frames, with the facts
that the coupling needs (transparency, the frame rule, the classification `CNorm` of each
position, the start, and the root's drain chains).

The invariant has three phases:

* A: the root before the fork (one fiber; positions on the start chain, `TrA0`);
* B: the child is live. The root is at a join position (`rS`, protocol facts `ProtoL`), or it
  waits in `contGet` (`rootWaitG`). The child is new, paused at a position, ceded, or blocked;
* C: the child is done. The root is at a join position that has not yet seen it (`ProtoD`), or
  woken by the join callback, or on a chain after the join (`DSeg`, frame `DFr`), or done.

The ready list holds fiber 0 iff the root can run and fiber 1 iff the child can run (`RLb`).
Track Q11 (batch 8.16): the proof is generic in the harness. Every root and child family is a
function of `HI : OneChildHarness.Harness` (its five closure terms `HI.N` and environment
`HI.env`), and each step of the harness's fixed code is a field of `HI` (proved per instance by
a symbolic run: `QueueHI.qHI` for the Queue harness, `DequeueHI.dHI` for the Dequeue harness).
The final specification is a value `Sp` (events and the blocked flag) and the bookkeeping at
the end of the script is `BKe Sp out q` (`QueueSpecSteps`; for the Queue harness
`Sp = specRun r [] s`, and `BKe` is `BK r s out q []` by definition). The only Queue-specific
lemma left here is `qq_seq` (it reads `Props.Phase7.Queue.events`).
-/

namespace CatsEffectInLean.Proofs.Phase8.QueueConcCore

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Proofs.Phase8.SeqEnv
open CatsEffectInLean.Proofs.Phase8.FamChain CatsEffectInLean.Proofs.Phase8.FamFrame
open CatsEffectInLean.Proofs.Phase8.QueueFam (LS cellC)
open CatsEffectInLean.Proofs.Phase8.QueueFam2 (rootEnd)
open CatsEffectInLean.Proofs.Phase8.QueueFam3 (DFr setD TrD TrA0 reD)
open CatsEffectInLean.Proofs.Phase8.QueueSpecSteps
open CatsEffectInLean.Proofs.Phase8.QueueFamL (doneL)
open CatsEffectInLean.Proofs.Phase8.OneChildHarness (HN Harness childNew_resume init_resume)
open CatsEffectInLean.Proofs.Phase8.MultiFiber (MStep MCStep GoodRes finFibers Spec)
open CatsEffectInLean.Proofs.Phase8.SingleFiber (LState yieldX cedeX obsOf)
open CatsEffectInLean.Proofs.Phase8.QueueSegs (cell0 cellRes cellWait childDone rootDone hJoined rootStart)
open CatsEffectInLean.Proofs.Phase8.JoinRoot (rootF)

set_option autoImplicit false
set_option maxRecDepth 20000

abbrev CM := CounterMask
abbrev cmm : MaskModel CM := counterMaskModel
/-- One step of a fiber of harness `HI`. -/
abbrev MH (HI : Harness) (s t : LS) : Prop := MStep {} cmm HI.env s t

/-- A root chain after the child is done (child entry `c`). -/
abbrev FDH (HI : Harness) (c : Fiber CM) (P : DFr CM → Prop) := FChain {} cmm HI.env (TrD c) P

/-- A root chain before the fork. -/
abbrev FA0H (HI : Harness) := FChain {} cmm HI.env (TrA0 (M := CM)) (fun _ : AFr CM => True)

/-! ## Heap relations -/

/-- The child's cells (`cellC`) of `H` are cells of `H'`. -/
def RootChg (H H' : Heap) : Prop := ∀ i : Nat, H.conts[i]? = some cellC → H'.conts[i]? = some cellC

theorem RootChg.refl (H : Heap) : RootChg H H := fun _ h => h

theorem RootChg.trans {H H' H'' : Heap} (a : RootChg H H') (b : RootChg H' H'') : RootChg H H'' :=
  fun i h => b i (a i h)

/-- The root's cells (`fiber = 0`) of `H` are cells of `H'`. -/
def RootKeep (H H' : Heap) : Prop :=
  ∀ (i : Nat) (v : ContState), H.conts[i]? = some v → v.fiber = 0 → H'.conts[i]? = some v

/-- A child step as the root sees it: the table, the child's callbacks, the ready list,
`broken`, `timers` are kept; handles grow; the root's cells are kept. -/
def SChg (s s' : LS) : Prop :=
  s'.1.fibers = s.1.fibers ∧ s'.1.fib.callbacks = s.1.fib.callbacks ∧ s'.1.heap.ready = s.1.heap.ready ∧
    s'.1.heap.broken = s.1.heap.broken ∧ s'.1.heap.timers = s.1.heap.timers ∧
    s.1.heap.handles ≤ s'.1.heap.handles ∧ RootKeep s.1.heap s'.1.heap

/-- The facts of every world: no broken invariant, no timer, handle 0 taken. -/
def HOK (h : Heap) : Prop := h.broken = none ∧ h.timers = [] ∧ 1 ≤ h.handles

/-- The ready list holds `fiber 0` iff `b0`, `fiber 1` iff `b1`, nothing else, no duplicate. -/
def RLb (rd : List Task) (b0 b1 : Bool) : Prop :=
  rd.Nodup ∧ (∀ t ∈ rd, (t = .fiber 0 ∧ b0 = true) ∨ (t = .fiber 1 ∧ b1 = true)) ∧
    (b0 = true → Task.fiber 0 ∈ rd) ∧ (b1 = true → Task.fiber 1 ∈ rd)

/-! ## The child interface -/

/-- The ceded child entry at a later world. -/
def cedeEntry (s : LS) (cbs : List (Nat × OutcomeCb)) (h : Heap) (fs : List (Fiber CM)) : Exec CM :=
  { fib := { s.1.fib with resumeTag := .cedeR, callbacks := cbs }, heap := h, fibers := fs }

section
variable (HI : Harness) (o : Nat) (Sp : List (Nat × Nat × Val) × Bool) (sv : List Val → List Val) (Ok : List Val → Prop)
  (CP : (CFr CM → LS) → CFr CM → Prop)

/-- After a `cede`: the `run()` of the ceded entry at any later world (owned fields and child
cells kept, any callbacks and table) is a good child position with that world. -/
def CedeOK (s : LS) : Prop :=
  MCStep s ∧ ∀ (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CM)) (h : Heap),
    ownC s.1.heap h = h → RootChg s.1.heap h →
    ∃ U' w', resume {} cmm HI.env (cedeEntry s cbs h fs) = .continue ⟨(U' w').1, (U' w').2, 512, 1024, false⟩ ∧
      CP U' w' ∧ (U' w').1.heap = h ∧ (U' w').1.fibers = fs ∧ (U' w').1.fib.callbacks = cbs

/-- A step of the child from `s` to a suspended state `X` (an op that blocks): the root's view
is kept, and the trace is the spec, which blocks. -/
def BlkX (s X : LS) : Prop :=
  X.2 = .endFiber ∧ X.1.fib.outcome = none ∧ X.1.fib.id = 1 ∧ X.1.fibers = s.1.fibers ∧
    X.1.fib.callbacks = s.1.fib.callbacks ∧ X.1.heap.ready = s.1.heap.ready ∧ X.1.heap.broken = s.1.heap.broken ∧
    X.1.heap.timers = s.1.heap.timers ∧ s.1.heap.handles ≤ X.1.heap.handles ∧ RootKeep s.1.heap X.1.heap ∧
    evs X.1.heap.out = Sp.1 ∧ Sp.2 = true

/-- What one child position does next: a step to a position (`SChg`), a `cede`, a step to a
suspended state, a block (the spec blocks with the trace so far), or the end of the script. -/
def CNorm (s : LS) : Prop :=
  (∃ U' w', MStep {} cmm HI.env s (U' w') ∧ CP U' w' ∧ SChg s (U' w')) ∨
  CedeOK HI CP s ∨
  (∃ X, MStep {} cmm HI.env s X ∧ BlkX Sp s X) ∨
  (s.2 = .endFiber ∧ evs s.1.heap.out = Sp.1 ∧ Sp.2 = true) ∨
  (∃ q w, s = HI.N.cBL o (sv q) [] w ∧ BKe Sp s.1.heap.out q ∧ Ok q)

end

/-- The kind-specific part of the proof. -/
structure ChildI (HI : Harness) (o : Nat) (Sp : List (Nat × Nat × Val) × Bool) (ss : List Val) where
  sv : List Val → List Val
  Ok : List Val → Prop
  CP : (CFr CM → LS) → CFr CM → Prop
  trc : ∀ U w, CP U w → TrC U
  frame : ∀ U w (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CM)) (H : Heap),
    CP U w → RootChg w.H H → CP U ⟨rt, cbs, fs, ownC w.H H⟩
  cls : ∀ U w, CP U w → CNorm HI o Sp sv Ok CP (U w)
  init : ∀ (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CM)) (H : Heap), H.out = [] →
    CP (HI.N.cBL o (sv []) (ss)) ⟨.execR, cbs, fs, H⟩
  drStep : ∀ a q (c : Fiber CM), Ok (a :: q) → Ok q ∧
    FDH HI c (fun _ => True) (HI.N.drL o (sv (a :: q)) c)
      (fun φ => HI.N.drL o (sv q) c (reD φ { φ.H with out := ev evDrained 0 a :: φ.H.out }))
  drEnd : ∀ (c : Fiber CM), Ok [] →
    FDH HI c (fun _ => True) (HI.N.drL o (sv []) c)
      (fun φ => rootEnd { φ.H with refs := sv [], trace := .outcomeCb .root (.succeeded .unit) :: φ.H.trace }
        [φ.g, c])

/-! ## Root join positions -/

/-- The root's positions in the join protocol (`QueueSegs.jp1` .. `jp7`, and `joinNext`). -/
inductive RK where
  | j0 | j1 | j2
  | j3 (ci : Nat) | j4 (ci : Nat)
  | j5 (ci hd : Nat) | j6 (ci hd : Nat) | j7 (ci hd : Nat)

/-- The root at join position `k` in frame `w`. -/
def rS (HI : Harness) (o : Nat) : RK → RFr CM → LS
  | .j0, w => HI.N.j0R o w
  | .j1, w => HI.N.jp1 o w.rt w.H [w.g, w.c]
  | .j2, w => HI.N.jp2 o w.rt w.H [w.g, w.c]
  | .j3 ci, w => HI.N.jp3 o w.rt w.H [w.g, w.c] ci
  | .j4 ci, w => HI.N.jp4 o w.rt w.H [w.g, w.c] ci
  | .j5 ci hd, w => HI.N.jp5 o w.rt w.H [w.g, w.c] ci hd
  | .j6 ci hd, w => HI.N.jp6 o w.rt w.H [w.g, w.c] ci hd
  | .j7 ci hd, w => HI.N.jp7 o w.rt w.H [w.g, w.c] ci hd

theorem rS_trR (HI : Harness) (o : Nat) (k : RK) : TrR (rS HI o k) := by
  cases k <;> exact ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- The protocol facts while the child is live (`cbs`: the child's callbacks). -/
def ProtoL : RK → List (Nat × OutcomeCb) → Heap → Prop
  | .j0, cbs, _ | .j1, cbs, _ | .j2, cbs, _ => cbs = []
  | .j3 ci, cbs, h | .j4 ci, cbs, h => cbs = [] ∧ h.conts[ci]? = some cell0
  | .j5 ci hd, cbs, h | .j6 ci hd, cbs, h | .j7 ci hd, cbs, h =>
    cbs = [(hd, .join ci)] ∧ 1 ≤ hd ∧ h.conts[ci]? = some cell0

/-- The protocol facts after the child is done. -/
def ProtoD : RK → Heap → Prop
  | .j5 ci _, h | .j6 ci _, h | .j7 ci _, h => h.conts[ci]? = some cellRes
  | _, _ => True

/-- A root step as the child sees it: owned fields, ready list, `broken`, `timers` kept,
handles grow, the child's cells kept. -/
def RootStep (H H' : Heap) : Prop :=
  H'.out = H.out ∧ H'.refs = H.refs ∧ H'.deferreds = H.deferreds ∧ H'.ready = H.ready ∧
    H'.broken = H.broken ∧ H'.timers = H.timers ∧ H.handles ≤ H'.handles ∧ RootChg H H'

theorem RootStep.refl (H : Heap) : RootStep H H :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, RootChg.refl H⟩

/-- The root changes the child entry at most by a new callback. -/
def CChg (c c' : Fiber CM) : Prop := c' = c ∨ ∃ x, c' = { c with callbacks := x :: c.callbacks }

theorem getElem?_append_cell (l : List ContState) (v : ContState) : (l ++ [v])[l.length]? = some v := by
  simp

theorem getElem?_append_old (l : List ContState) (v : ContState) (i : Nat) (x : ContState)
    (h : l[i]? = some x) : (l ++ [v])[i]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

theorem rootStep_append (H : Heap) (v : ContState) :
    RootStep H { H with conts := H.conts ++ [v] } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, fun i h => getElem?_append_old _ _ i _ h⟩

theorem rootStep_handle (H : Heap) : RootStep H { H with handles := H.handles + 1 } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_succ _, RootChg.refl H⟩

/-- One root step while the child is live: to the next join position, or to the suspended
state `jp8`. -/
theorem rstep_live (HI : Harness) (o : Nat) (k : RK) (w : RFr CM) (hc : w.c.outcome = none)
    (hp : ProtoL k w.c.callbacks w.H) (hh : 1 ≤ w.H.handles) :
    (∃ k' H' c', MH HI (rS HI o k w) (rS HI o k' ⟨w.rt, w.g, c', H'⟩) ∧ CChg w.c c' ∧ ProtoL k' c'.callbacks H' ∧
      RootStep w.H H') ∨
    (∃ ci hd, k = .j7 ci hd ∧ w.H.conts[ci]? = some cell0 ∧ w.c.callbacks = [(hd, .join ci)] ∧ 1 ≤ hd ∧
      MH HI (rS HI o k w) (HI.N.jp8 o w.rt w.H [w.g, w.c] ci hd)) := by
  obtain ⟨rt, g, c, H⟩ := w
  cases k with
  | j0 => exact .inl ⟨.j1, H, c, HI.j0_jp1 o rt g c H hc, .inl rfl, hp, RootStep.refl H⟩
  | j1 => exact .inl ⟨.j2, H, c,  HI.jp1_jp2 o rt H _, .inl rfl, hp, RootStep.refl H⟩
  | j2 => exact .inl ⟨.j3 H.conts.length, _, c,  HI.jp2_jp3 o rt H _, .inl rfl,
      ⟨hp, getElem?_append_cell _ _⟩, rootStep_append H _⟩
  | j3 ci => exact .inl ⟨.j4 ci, H, c,  HI.jp3_jp4 o rt H _ ci, .inl rfl, hp, RootStep.refl H⟩
  | j4 ci =>
    obtain ⟨hcb, hcell⟩ := hp
    refine .inl ⟨.j5 ci H.handles, _, _, HI.jp4_jp5 o rt H g c ci hc, .inr ⟨_, rfl⟩, ?_, rootStep_handle H⟩
    simp only at hcb
    exact ⟨by simp [hcb], hh, hcell⟩
  | j5 ci hd => exact .inl ⟨.j6 ci hd, H, c,  HI.jp5_jp6 o rt H _ ci hd, .inl rfl, hp, RootStep.refl H⟩
  | j6 ci hd => exact .inl ⟨.j7 ci hd, H, c,  HI.jp6_jp7 o rt H _ ci hd, .inl rfl, hp, RootStep.refl H⟩
  | j7 ci hd => exact .inr ⟨ci, hd, rfl, hp.2.2, hp.1, hp.2.1,  HI.jp7_jp8 o rt H _ ci hd hp.2.2⟩

/-- One root step after the child is done, at a position that does not read the child. The
positions that read it (`j0`, `j4`, `j7`) start the chains after the join (`DSeg`). -/
theorem rstep_done (HI : Harness) (o : Nat) (k : RK) (w : RFr CM) (hp : ProtoD k w.H) :
    (∃ k' H', MH HI (rS HI o k w) (rS HI o k' ⟨w.rt, w.g, w.c, H'⟩) ∧ ProtoD k' H' ∧ RootStep w.H H') ∨
    k = .j0 ∨ (∃ ci, k = .j4 ci) ∨ (∃ ci hd, k = .j7 ci hd) := by
  obtain ⟨rt, g, c, H⟩ := w
  cases k with
  | j0 => exact .inr (.inl rfl)
  | j1 => exact .inl ⟨.j2, H,  HI.jp1_jp2 o rt H _, trivial, RootStep.refl H⟩
  | j2 => exact .inl ⟨.j3 H.conts.length, _,  HI.jp2_jp3 o rt H _, trivial, rootStep_append H _⟩
  | j3 ci => exact .inl ⟨.j4 ci, H,  HI.jp3_jp4 o rt H _ ci, trivial, RootStep.refl H⟩
  | j4 ci => exact .inr (.inr (.inl ⟨ci, rfl⟩))
  | j5 ci hd => exact .inl ⟨.j6 ci hd, H,  HI.jp5_jp6 o rt H _ ci hd, hp, RootStep.refl H⟩
  | j6 ci hd => exact .inl ⟨.j7 ci hd, H,  HI.jp6_jp7 o rt H _ ci hd, hp, RootStep.refl H⟩
  | j7 ci hd => exact .inr (.inr (.inr ⟨ci, hd, rfl⟩))

/-! ## The root after the join (frame `DFr`) -/

theorem trD_eq {c : Fiber CM} {F : DFr CM → LS} (hF : TrD c F) (φ : DFr CM) :
    F ⟨φ.rt, φ.g, φ.H⟩ = setD (F φ) φ := by
  have h := hF.1 φ φ
  have e : ({ φ.H with ready := φ.H.ready } : Heap) = φ.H := rfl
  rw [e] at h
  exact h

/-- `run()` of the paused root at a later world that differs in the ready list and in the
root's own table entry. -/
theorem trD_resume (env : UserEnv) {c : Fiber CM} {F : DFr CM → LS} (hF : TrD c F) (φ : DFr CM) (rd : List Task)
    (g' : Fiber CM) :
    resume {} cmm env { fib := pauseEntry (F φ), heap := { (F φ).1.heap with ready := rd }, fibers := [g', c] } =
      .continue ⟨(F ⟨.autoCedeR, g', { φ.H with ready := rd }⟩).1, (F ⟨.autoCedeR, g', { φ.H with ready := rd }⟩).2,
        512, 1024, false⟩ := by
  rw [resume_autoCede {} cmm env _ (F φ).2 _ _ rfl rfl]
  have h := hF.1 φ ⟨.autoCedeR, g', { φ.H with ready := rd }⟩
  simp only at h
  rw [h]
  have hio := (hF.2.1 φ).1
  have hfs := (hF.2.2 φ).2.2
  simp only [setD, hfs]
  congr 3
  simp only [pauseEntry]
  cases e : (F φ).1.fib
  simp_all

section
variable {HI : Harness} {o : Nat} {Sp : List (Nat × Nat × Val) × Bool} {ss : List Val} (I : ChildI HI o Sp ss)

/-- The `joined` event of the root. -/
abbrev JEv : Val := ev evJoined 0 (Val.ocSucceeded .unit)

/-- Before the join event: the child's trace and final contents `q` in the state cell. -/
def FinK (q : List Val) (H : Heap) : Prop := BKe Sp H.out q ∧ H.refs = I.sv q ∧ I.Ok q

/-- After the join event. -/
def JK (q : List Val) (H : Heap) : Prop :=
  ∃ out', H.out = JEv :: out' ∧ BKe Sp out' q ∧ H.refs = I.sv q ∧ I.Ok q

/-- In the drain, contents `qr` left: the trace with their drain events is the spec. -/
def DK (qr : List Val) (H : Heap) : Prop :=
  evs (drainedOut qr ++ H.out) = Sp.1 ∧ Sp.2 = false

/-- The chains of the root after the child is done (contents `q`): precondition, start, end,
bookkeeping, rank. -/
inductive DSeg (q : List Val) : (DFr CM → Prop) → (DFr CM → LS) → (DFr CM → LS) → (DFr CM → Prop) → Nat → Prop
  | j0d : DSeg q (fun _ => True) (HI.N.j0D o childDone)
      (fun φ => HI.N.jnD o childDone (reD φ (hJoined φ.H (Val.ocSucceeded .unit)))) (fun φ => FinK I q φ.H) (q.length + 4)
  | jp4d (ci : Nat) : DSeg q (fun _ => True) (fun φ => HI.N.jp4 o φ.rt φ.H [φ.g, childDone] ci)
      (fun φ => HI.N.jnD o childDone (reD φ (hJoined φ.H (Val.ocSucceeded .unit)))) (fun φ => FinK I q φ.H) (q.length + 4)
  | jp7d (ci hd : Nat) : DSeg q (fun φ => φ.H.conts[ci]? = some cellRes) (fun φ => HI.N.jp7 o φ.rt φ.H [φ.g, childDone] ci hd)
      (fun φ => HI.N.jnD o childDone (reD φ (hJoined φ.H (Val.ocSucceeded .unit)))) (fun φ => FinK I q φ.H) (q.length + 4)
  | jnc : DSeg q (fun _ => True) (HI.N.jnD o childDone) (HI.N.cnD o childDone) (fun φ => JK I q φ.H) (q.length + 3)
  | cnd : DSeg q (fun _ => True) (HI.N.cnD o childDone) (fun φ => HI.N.dr o φ.rt φ.H [φ.g, childDone])
      (fun φ => JK I q φ.H) (q.length + 2)
  | drs (a : Val) (qr : List Val) : I.Ok (a :: qr) →
      DSeg q (fun _ => True) (HI.N.drL o (I.sv (a :: qr)) childDone)
        (fun φ => HI.N.drL o (I.sv qr) childDone (reD φ { φ.H with out := ev evDrained 0 a :: φ.H.out }))
        (fun φ => DK (Sp := Sp) (a :: qr) φ.H) (qr.length + 2)
  | dre : I.Ok [] → DSeg q (fun _ => True) (HI.N.drL o (I.sv []) childDone)
      (fun φ => rootEnd { φ.H with refs := I.sv [], trace := .outcomeCb .root (.succeeded .unit) :: φ.H.trace }
        [φ.g, childDone])
      (fun φ => DK (Sp := Sp) [] φ.H) 1

theorem dseg_chain {q : List Val} {P : DFr CM → Prop} {S T : DFr CM → LS} {J : DFr CM → Prop} {n : Nat}
    (h : DSeg I q P S T J n) : FDH HI childDone P S T := by
  cases h with
  | j0d => exact HI.j0_done_D o childDone (.succeeded .unit)
  | jp4d ci => exact HI.jp4_done_D o ci childDone (.succeeded .unit)
  | jp7d ci hd => exact HI.jp7_res_D o ci hd childDone
  | jnc => exact HI.jn_cn_D o childDone (.succeeded .unit)
  | cnd => exact HI.cn_dr_D o childDone
  | drs a qr hok => exact (I.drStep a qr childDone hok).2
  | dre hok => exact I.drEnd childDone hok

/-- Precondition and bookkeeping depend on the heap only (not on its ready list). -/
theorem dseg_frame {q : List Val} {P : DFr CM → Prop} {S T : DFr CM → LS} {J : DFr CM → Prop} {n : Nat}
    (h : DSeg I q P S T J n) (φ : DFr CM) (rt : ResumeTag) (g : Fiber CM) (rd : List Task) (hP : P φ) (hJ : J φ) :
    P ⟨rt, g, { φ.H with ready := rd }⟩ ∧ J ⟨rt, g, { φ.H with ready := rd }⟩ := by
  cases h <;> exact ⟨hP, hJ⟩

theorem drainedOut_cons (a : Val) (q out : List Val) :
    drainedOut (a :: q) ++ out = drainedOut q ++ (ev evDrained 0 a :: out) := by
  simp [drainedOut]

/-- The end of a chain is the start of the next chain (smaller rank), or the root's end. -/
theorem dseg_end {q : List Val} {P : DFr CM → Prop} {S T : DFr CM → LS} {J : DFr CM → Prop} {n : Nat}
    (h : DSeg I q P S T J n) (φ : DFr CM) (hP : P φ) (hJ : J φ) :
    (∃ P' S' T' J' n' φ', DSeg I q P' S' T' J' n' ∧ n' < n ∧ T φ = S' φ' ∧ P' φ' ∧ J' φ' ∧
      φ'.rt = φ.rt ∧ φ'.g = φ.g ∧ φ'.H.ready = φ.H.ready ∧ φ'.H.broken = φ.H.broken ∧ φ'.H.timers = φ.H.timers) ∨
    (∃ H, T φ = rootEnd H [φ.g, childDone] ∧ evs H.out = Sp.1 ∧ Sp.2 = false ∧
      H.ready = φ.H.ready ∧ H.broken = φ.H.broken ∧ H.timers = φ.H.timers) := by
  cases h with
  | j0d | jp4d _ | jp7d _ _ =>
    obtain ⟨hb, hr, hok⟩ := hJ
    exact .inl ⟨_, _, _, _, _, _, .jnc, by omega, rfl, trivial, ⟨_, rfl, hb, hr, hok⟩, rfl, rfl, rfl, rfl, rfl⟩
  | jnc => exact .inl ⟨_, _, _, _, _, φ, .cnd, by omega, rfl, trivial, hJ, rfl, rfl, rfl, rfl, rfl⟩
  | cnd =>
    obtain ⟨out', hout, hb, hr, hok⟩ := hJ
    have hd := bke_end hb
    rw [← hout] at hd
    have eH : φ.H = { φ.H with refs := I.sv q } := by rw [← hr]
    cases q with
    | nil =>
      refine .inl ⟨_, _, _, _, _, φ, .dre hok, by simp, ?_, trivial, ?_, rfl, rfl, rfl, rfl, rfl⟩
      · show HI.N.dr o φ.rt φ.H [φ.g, childDone] = HI.N.dr o φ.rt { φ.H with refs := I.sv [] } [φ.g, childDone]
        rw [← eH]
      · exact hd
    | cons a qr =>
      refine .inl ⟨_, _, _, _, _, φ, .drs a qr hok, by simp, ?_, trivial, ?_, rfl, rfl, rfl, rfl, rfl⟩
      · show HI.N.dr o φ.rt φ.H [φ.g, childDone] =
          HI.N.dr o φ.rt { φ.H with refs := I.sv (a :: qr) } [φ.g, childDone]
        rw [← eH]
      · exact hd
  | drs a qr hok =>
    have hok' := (I.drStep a qr childDone hok).1
    obtain ⟨he, hf⟩ := hJ
    rw [drainedOut_cons] at he
    cases qr with
    | nil =>
      exact .inl ⟨_, _, _, _, _, _, .dre hok', by omega, rfl, trivial, ⟨he, hf⟩, rfl, rfl, rfl, rfl, rfl⟩
    | cons b qr' =>
      exact .inl ⟨_, _, _, _, _, _, .drs b qr' hok', by simp, rfl, trivial, ⟨he, hf⟩, rfl, rfl, rfl, rfl, rfl⟩
  | dre hok =>
    obtain ⟨he, hf⟩ := hJ
    exact .inr ⟨_, rfl, by simpa [drainedOut] using he, hf, rfl, rfl, rfl⟩

/-- A position of the root after the join: on a chain, precondition and bookkeeping hold. -/
def PPos (V : DFr CM → LS) (φ : DFr CM) : Prop :=
  ∃ q P S T J n, DSeg I q P S T J n ∧ OnF {} cmm HI.env (TrD childDone) P S V T ∧ P φ ∧ J φ

/-- Each position steps to a position (same frame), or is the root's end. -/
theorem pnorm (V : DFr CM → LS) (φ : DFr CM) (hV : PPos I V φ) :
    (∃ V' φ', V φ = V' φ' ∧ PPos I V' φ' ∧ TrD childDone V' ∧ φ'.rt = φ.rt ∧ φ'.g = φ.g ∧
      φ'.H.ready = φ.H.ready ∧ φ'.H.broken = φ.H.broken ∧ φ'.H.timers = φ.H.timers ∧
      ∃ V'', MH HI (V' φ') (V'' φ') ∧ PPos I V'' φ') ∨
    (∃ H, V φ = rootEnd H [φ.g, childDone] ∧ evs H.out = Sp.1 ∧ Sp.2 = false ∧
      H.ready = φ.H.ready ∧ H.broken = φ.H.broken ∧ H.timers = φ.H.timers) := by
  obtain ⟨q, P, S, T, J, n, hs, hon, hP, hJ⟩ := hV
  induction n using Nat.strongRecOn generalizing P S T J V φ with
  | _ n ih =>
    rcases onF_next hon with rfl | ⟨htr, V', hst, hon'⟩
    · rcases dseg_end I hs φ hP hJ with ⟨P', S', T', J', n', φ', hs', hlt, he, hP', hJ', h1, h2, h3, h4, h5⟩ | hend
      · have hon2 : OnF {} cmm HI.env (TrD childDone) P' S' S' T' := onF_start (dseg_chain I hs')
        rcases ih n' hlt S' φ' P' S' T' J' hs' hon2 hP' hJ' with
          ⟨V2, φ2, e2, hp2, ht2, g1, g2, g3, g4, g5, hrest⟩ | ⟨H, e2, hev, hfl, g3, g4, g5⟩
        · refine .inl ⟨V2, φ2, he.trans e2, hp2, ht2, ?_, ?_, ?_, ?_, ?_, hrest⟩
          · rw [g1, h1]
          · rw [g2, h2]
          · rw [g3, h3]
          · rw [g4, h4]
          · rw [g5, h5]
        · refine .inr ⟨H, ?_, hev, hfl, ?_, ?_, ?_⟩
          · rw [he, e2, h2]
          · rw [g3, h3]
          · rw [g4, h4]
          · rw [g5, h5]
      · exact .inr hend
    · exact .inl ⟨V, φ, rfl, ⟨q, P, S, T, J, n, hs, hon, hP, hJ⟩, htr, rfl, rfl, rfl, rfl, rfl,
        V', hst φ hP, ⟨q, P, S, T, J, n, hs, hon', hP, hJ⟩⟩

end

/-! ## Small facts -/

theorem rlb_append0 {rd : List Task} {b1 : Bool} (h : RLb rd false b1) : RLb (rd ++ [.fiber 0]) true b1 := by
  obtain ⟨hn, hm, _, h1⟩ := h
  refine ⟨?_, ?_, fun _ => by simp, fun hb => List.mem_append_left _ (h1 hb)⟩
  · rw [List.nodup_append]
    refine ⟨hn, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb e
    simp only [List.mem_singleton] at hb
    subst hb e
    rcases hm _ ha with ⟨_, h⟩ | ⟨h, _⟩ <;> simp_all
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · rcases hm t ht with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp_all
    · simp_all

theorem rlb_append1 {rd : List Task} {b0 : Bool} (h : RLb rd b0 false) : RLb (rd ++ [.fiber 1]) b0 true := by
  obtain ⟨hn, hm, h0, _⟩ := h
  refine ⟨?_, ?_, fun hb => List.mem_append_left _ (h0 hb), fun _ => by simp⟩
  · rw [List.nodup_append]
    refine ⟨hn, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb e
    simp only [List.mem_singleton] at hb
    subst hb e
    rcases hm _ ha with ⟨h, _⟩ | ⟨_, h⟩ <;> simp_all
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · rcases hm t ht with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp_all
    · simp_all

theorem rlb_nil_iff {rd : List Task} {b0 b1 : Bool} (h : RLb rd b0 b1) (he : rd = []) : b0 = false ∧ b1 = false := by
  obtain ⟨_, _, h0, h1⟩ := h
  subst he
  constructor
  · cases b0 <;> simp_all
  · cases b1 <;> simp_all

theorem rlb_ff {rd : List Task} (h : RLb rd false false) : rd = [] := by
  obtain ⟨_, hm, _, _⟩ := h
  cases rd with
  | nil => rfl
  | cons t _ => rcases hm t (by simp) with ⟨_, h⟩ | ⟨_, h⟩ <;> simp at h

theorem rlb_erase {rd : List Task} {b0 b1 : Bool} (h : RLb rd b0 b1) (i : Nat) (hi : i < rd.length) :
    (rd[i] = .fiber 0 ∧ b0 = true ∧ RLb (rd.eraseIdx i) false b1) ∨
    (rd[i] = .fiber 1 ∧ b1 = true ∧ RLb (rd.eraseIdx i) b0 false) := by
  obtain ⟨hn, hm, h0, h1⟩ := h
  have hmem : rd[i] ∈ rd := List.getElem_mem hi
  have hne : rd[i] ∉ rd.eraseIdx i := by
    intro hx
    obtain ⟨j, hj, hji, e⟩ := List.mem_eraseIdx_iff_getElem.mp hx
    exact hji ((hn.getElem_inj).mp e)
  have hsub : ∀ t ∈ rd.eraseIdx i, t ∈ rd := fun t ht => List.mem_of_mem_eraseIdx ht
  have hkeep : ∀ t ∈ rd, t ≠ rd[i] → t ∈ rd.eraseIdx i := by
    intro t ht hti
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem ht
    refine List.mem_eraseIdx_iff_getElem.mpr ⟨j, hj, ?_, e⟩
    rintro rfl; exact hti e.symm
  have hn' := List.Nodup.eraseIdx i hn
  rcases hm _ hmem with ⟨e, hb⟩ | ⟨e, hb⟩
  · refine .inl ⟨e, hb, hn', ?_, by simp, ?_⟩
    · intro t ht
      rcases hm t (hsub t ht) with ⟨e', _⟩ | ⟨e', h'⟩
      · subst e'; rw [← e] at ht; exact absurd ht hne
      · exact .inr ⟨e', h'⟩
    · intro hb1
      exact hkeep _ (h1 hb1) (by rw [e]; simp)
  · refine .inr ⟨e, hb, hn', ?_, ?_, by simp⟩
    · intro t ht
      rcases hm t (hsub t ht) with ⟨e', h'⟩ | ⟨e', _⟩
      · exact .inl ⟨e', h'⟩
      · subst e'; rw [← e] at ht; exact absurd ht hne
    · intro hb0
      exact hkeep _ (h0 hb0) (by rw [e]; simp)

theorem ownC_self_iff (A h : Heap) : ownC A h = h ↔ h.refs = A.refs ∧ h.out = A.out ∧ h.deferreds = A.deferreds := by
  constructor
  · intro e
    rw [← e]
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h1, h2, h3⟩
    cases h
    simp only [ownC] at *
    subst h1 h2 h3
    rfl

/-- The owned fields agree. -/
def OwnEq (h h' : Heap) : Prop := h'.out = h.out ∧ h'.refs = h.refs ∧ h'.deferreds = h.deferreds

theorem ownC_keep {A h h' : Heap} (e : ownC A h = h) (he : OwnEq h h') : ownC A h' = h' := by
  rw [ownC_self_iff] at e ⊢
  obtain ⟨a, b, c⟩ := e
  obtain ⟨x, y, z⟩ := he
  exact ⟨y.trans a, x.trans b, z.trans c⟩

theorem fiber_cbs_eta (f : Fiber CM) : { f with callbacks := f.callbacks } = f := by cases f; rfl

theorem trC_cbs {F : CFr CM → LS} (hF : TrC F) (w : CFr CM) : (F w).1.fib.callbacks = w.cbs := by
  rw [trC_eq hF w]; rfl

theorem trC_heap_at {F : CFr CM → LS} (hF : TrC F) (w : CFr CM) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb))
    (fs : List (Fiber CM)) (h : Heap) (hown : ownC (F w).1.heap h = h) :
    (F ⟨rt, cbs, fs, ownC w.H h⟩).1.heap = h := by
  rw [trC_at hF w rt cbs fs h]; exact hown

theorem trC_conts {F : CFr CM → LS} (hF : TrC F) (w : CFr CM) : (F w).1.heap.conts = w.H.conts := by
  rw [trC_heap hF w]; rfl

theorem rootChg_set (H : Heap) (ci : Nat) (v : ContState) (hc : H.conts[ci]? = some cell0) :
    RootChg H { H with conts := H.conts.set ci v } := by
  intro i hi
  simp only [List.getElem?_set]
  by_cases e : ci = i
  · subst e; rw [hc] at hi; cases hi
  · simp [e, hi]

theorem rootKeep_refl (H H' : Heap) (e : H'.conts = H.conts) : RootKeep H H' := by
  intro i v h _; rw [e]; exact h

theorem protoL_keep {k : RK} {cbs : List (Nat × OutcomeCb)} {h h' : Heap} (hp : ProtoL k cbs h)
    (hk : RootKeep h h') : ProtoL k cbs h' := by
  cases k with
  | j0 | j1 | j2 => exact hp
  | j3 ci | j4 ci => exact ⟨hp.1, hk ci _ hp.2 rfl⟩
  | j5 ci hd | j6 ci hd | j7 ci hd => exact ⟨hp.1, hp.2.1, hk ci _ hp.2.2 rfl⟩

theorem protoD_keep {k : RK} {h h' : Heap} (hp : ProtoD k h) (e : h'.conts = h.conts) : ProtoD k h' := by
  cases k <;> simp_all [ProtoD]

theorem getElem?_set_eq {l : List ContState} {i : Nat} {x v : ContState} (h : l[i]? = some x) :
    (l.set i v)[i]? = some v := by
  have hi := (List.getElem?_eq_some_iff.mp h).1
  simp [hi]

/-- One iteration at `EndFiber`. -/
theorem step_end_none (env : UserEnv) (x : Exec CM) (c a : Nat) (h : x.fib.outcome = none) :
    step {} cmm env true ⟨x, .endFiber, c, a, false⟩ = .suspended x := by
  simp [step, h, Loop.flush]

theorem step_end_some (env : UserEnv) (x : Exec CM) (c a : Nat) (oc : Outcome) (h : x.fib.outcome = some oc) :
    step {} cmm env true ⟨x, .endFiber, c, a, false⟩ = .done oc x := by
  simp [step, h]

/-! ## The invariant -/

section
variable {HI : Harness} {o : Nat} {Sp : List (Nat × Nat × Val) × Bool} {ss : List Val} (I : ChildI HI o Sp ss) (io : IO)

/-- The child entry while the child is live (`true`: it is in the ready list). -/
inductive CL : Fiber CM → Heap → Bool → Prop
  | new (cbs : List (Nat × OutcomeCb)) (h : Heap) : h.out = [] → h.refs = I.sv [] →
      CL (HI.N.childNew o (ss) cbs) h true
  | paused (U : CFr CM → LS) (w : CFr CM) (cbs : List (Nat × OutcomeCb)) (h : Heap) : I.CP U w →
      ownC (U w).1.heap h = h → RootChg (U w).1.heap h → CL { pauseEntry (U w) with callbacks := cbs } h true
  | ceded (s : LS) (cbs : List (Nat × OutcomeCb)) (h : Heap) : CedeOK HI I.CP s → s.1.fib.outcome = none →
      ownC s.1.heap h = h → RootChg s.1.heap h → CL { s.1.fib with resumeTag := .cedeR, callbacks := cbs } h true
  | blocked (c : Fiber CM) (h : Heap) : c.outcome = none → evs h.out = Sp.1 →
      Sp.2 = true → CL c h false

/-- The root entry while the child is live (`cbs`: the child's callbacks). -/
inductive RB : Fiber CM → List (Nat × OutcomeCb) → Heap → Bool → Prop
  | paused (k : RK) (w0 : RFr CM) (cbs : List (Nat × OutcomeCb)) (h : Heap) : ProtoL k cbs h →
      RB (pauseEntry (rS HI o k w0)) cbs h true
  | wait (rt : ResumeTag) (ci hd : Nat) (cbs : List (Nat × OutcomeCb)) (h : Heap) : cbs = [(hd, .join ci)] →
      1 ≤ hd → h.conts[ci]? = some cellWait → RB (HI.N.rootWaitG o rt ci hd) cbs h false

/-- The root entry after the child is done. -/
inductive RC : Fiber CM → Heap → Bool → Prop
  | paused (k : RK) (w0 : RFr CM) (h : Heap) (q : List Val) : ProtoD k h → FinK I q h →
      RC (pauseEntry (rS HI o k w0)) h true
  | woken (rt : ResumeTag) (ci hd : Nat) (h : Heap) (q : List Val) : FinK I q h →
      RC (HI.N.rootWokenG o rt ci hd (Val.ocSucceeded .unit)) h true
  | pp (V : DFr CM → LS) (φ : DFr CM) (h : Heap) : PPos I V φ → TrD childDone V →
      h = { (V φ).1.heap with ready := h.ready } → RC (pauseEntry (V φ)) h true
  | done (h : Heap) : evs h.out = Sp.1 → Sp.2 = false → RC rootDone h false

/-- The facts of every world after the child is done. -/
def HOK2 (h : Heap) : Prop := h.broken = none ∧ h.timers = []

/-- The start chain of the root. -/
abbrev OnA (V : AFr CM → LS) : Prop :=
  OnF {} cmm HI.env (TrA0 (M := CM)) (fun _ => True) (fun w => rootStart w.rt w.g io) V
    (fun w => HI.N.jStartL o w.rt w.g (ss) (I.sv []))

/-- A good world between tasks. -/
inductive Idle : List (Fiber CM) → Heap → Prop
  | init : Idle [Fiber.new cmm 0 .unit 0 io (some .root)] { refs := [], ready := [.fiber 0] }
  | a (V : AFr CM → LS) (u : AFr CM) : OnA I io V → TrA0 V →
      Idle [pauseEntry (V u)] { (V u).1.heap with ready := [.fiber 0] }
  | b (g c : Fiber CM) (h : Heap) (b0 b1 : Bool) : HOK h → RLb h.ready b0 b1 → CL I c h b1 →
      RB (HI := HI) (o := o) g c.callbacks h b0 → Idle [g, c] h
  | c (g : Fiber CM) (h : Heap) (b0 : Bool) : HOK2 h → RLb h.ready b0 false → RC I g h b0 → Idle [g, childDone] h

/-- A good running state. -/
inductive Run : Exec CM → IO → Prop
  | a (V : AFr CM → LS) (u : AFr CM) : OnA I io V → Run (V u).1 (V u).2
  | rb (k : RK) (w : RFr CM) (b1 : Bool) : HOK w.H → RLb w.H.ready false b1 → CL I w.c w.H b1 →
      ProtoL k w.c.callbacks w.H → Run (rS HI o k w).1 (rS HI o k w).2
  | jp8 (rt : ResumeTag) (H : Heap) (g c : Fiber CM) (ci hd : Nat) (b1 : Bool) : HOK H → RLb H.ready false b1 →
      CL I c H b1 → c.callbacks = [(hd, .join ci)] → 1 ≤ hd → H.conts[ci]? = some cell0 →
      Run (HI.N.jp8 o rt H [g, c] ci hd).1 (HI.N.jp8 o rt H [g, c] ci hd).2
  | cb (U : CFr CM → LS) (w : CFr CM) (g c0 : Fiber CM) (b0 : Bool) : I.CP U w → w.fs = [g, c0] →
      HOK (U w).1.heap → RLb (U w).1.heap.ready b0 false → RB (HI := HI) (o := o) g w.cbs (U w).1.heap b0 → Run (U w).1 (U w).2
  | cblk (X : LS) (g c0 : Fiber CM) (b0 : Bool) : X.2 = .endFiber → X.1.fib.outcome = none → X.1.fib.id = 1 →
      X.1.fibers = [g, c0] → HOK X.1.heap → RLb X.1.heap.ready b0 false → RB (HI := HI) (o := o) g X.1.fib.callbacks X.1.heap b0 →
      evs X.1.heap.out = Sp.1 → Sp.2 = true → Run X.1 X.2
  | cdone (s : LS) (g c0 : Fiber CM) (b0 : Bool) : s.2 = .endFiber → s.1.fib = childDone → s.1.fibers = [g, c0] →
      HOK2 s.1.heap → RLb s.1.heap.ready b0 false → RC I g s.1.heap b0 → Run s.1 s.2
  | rc (k : RK) (w : RFr CM) (q : List Val) : w.c = childDone → HOK2 w.H → w.H.ready = [] → ProtoD k w.H →
      FinK I q w.H → Run (rS HI o k w).1 (rS HI o k w).2
  | p (V : DFr CM → LS) (φ : DFr CM) : PPos I V φ → HOK2 φ.H → φ.H.ready = [] → Run (V φ).1 (V φ).2
  | pend (H : Heap) (g : Fiber CM) : evs H.out = Sp.1 → Sp.2 = false →
      HOK2 H → H.ready = [] → Run (rootEnd H [g, childDone]).1 (rootEnd H [g, childDone]).2

/-! ### The invariant under changes of the other fiber -/

theorem cl_outcome {c : Fiber CM} {h : Heap} {b : Bool} (hc : CL I c h b) : c.outcome = none := by
  cases hc with
  | new => rfl
  | paused U w cbs h hp => exact ((I.trc U w hp).2 w).2.2
  | ceded s cbs h _ ho => exact ho
  | blocked c h ho => exact ho

/-- The root changes the child entry (a new callback) and the shared heap fields. -/
theorem cl_root {c c' : Fiber CM} {h h' : Heap} {b : Bool} (hc : CL I c h b)
    (hcc : ∃ cbs, c' = { c with callbacks := cbs }) (he : OwnEq h h') (hr : RootChg h h') : CL I c' h' b := by
  obtain ⟨cbs', rfl⟩ := hcc
  cases hc with
  | new cbs h ho hr0 => exact .new cbs' h' (he.1.trans ho) (he.2.1.trans hr0)
  | paused U w cbs h hp hown hrc => exact .paused U w cbs' h' hp (ownC_keep hown he) (hrc.trans hr)
  | ceded s cbs h hcd ho hown hrc => exact .ceded s cbs' h' hcd ho (ownC_keep hown he) (hrc.trans hr)
  | blocked c h ho hev hf => exact .blocked _ h' ho (by rw [he.1]; exact hev) hf

theorem cl_root' {c : Fiber CM} {h h' : Heap} {b : Bool} (hc : CL I c h b) (he : OwnEq h h') (hr : RootChg h h') :
    CL I c h' b := by
  exact cl_root I hc ⟨c.callbacks, (fiber_cbs_eta c).symm⟩ he hr

theorem cchg_ex {c c' : Fiber CM} (h : CChg c c') : ∃ cbs, c' = { c with callbacks := cbs } := by
  obtain h | ⟨x, h⟩ := h
  · exact ⟨c.callbacks, h.trans (fiber_cbs_eta c).symm⟩
  · exact ⟨_, h⟩

/-- The child changes the shared heap as `SChg` allows. -/
theorem rb_child {g : Fiber CM} {cbs : List (Nat × OutcomeCb)} {h h' : Heap} {b0 : Bool} (hb : RB (HI := HI) (o := o) g cbs h b0)
    (hk : RootKeep h h') : RB (HI := HI) (o := o) g cbs h' b0 := by
  cases hb with
  | paused k w0 cbs h hp => exact .paused k w0 cbs h' (protoL_keep hp hk)
  | wait rt ci hd cbs h e hd1 hw => exact .wait rt ci hd cbs h' e hd1 (hk ci _ hw rfl)

theorem rb_outcome {g : Fiber CM} {cbs : List (Nat × OutcomeCb)} {h : Heap} {b0 : Bool} (hb : RB (HI := HI) (o := o) g cbs h b0) :
    g.outcome = none := by
  cases hb with
  | paused k w0 cbs h hp => exact ((rS_trR HI o k).2 w0).2.2
  | wait => rfl

end

/-! ## Yields -/

theorem finFibers_yieldX (s : LS) : finFibers (yieldX s) = s.1.fibers.set s.1.fib.id (pauseEntry s) := rfl

theorem yieldX_heap (s : LS) : (yieldX s).heap = { s.1.heap with ready := s.1.heap.ready ++ [.fiber s.1.fib.id] } := rfl

theorem finFibers_cedeX (s : LS) :
    finFibers (cedeX s) = s.1.fibers.set s.1.fib.id { s.1.fib with resumeTag := .cedeR } := rfl

theorem cedeX_heap (s : LS) : (cedeX s).heap = { s.1.heap with ready := s.1.heap.ready ++ [.fiber s.1.fib.id] } := rfl

theorem yield_R {F : RFr CM → LS} (hF : TrR F) (w : RFr CM) :
    finFibers (yieldX (F w)) = [pauseEntry (F w), w.c] ∧
      (yieldX (F w)).heap = { w.H with ready := w.H.ready ++ [.fiber 0] } := by
  rw [finFibers_yieldX, yieldX_heap, (hF.2 w).2.1, trR_fibers hF w, trR_heap hF w]
  exact ⟨rfl, rfl⟩

theorem yield_C {F : CFr CM → LS} (hF : TrC F) (w : CFr CM) :
    finFibers (yieldX (F w)) = w.fs.set 1 (pauseEntry (F w)) ∧
      (yieldX (F w)).heap = { (F w).1.heap with ready := (F w).1.heap.ready ++ [.fiber 1] } := by
  rw [finFibers_yieldX, yieldX_heap, (hF.2 w).2.1, trC_fibers hF w]
  exact ⟨rfl, rfl⟩

theorem trD_fields {c : Fiber CM} {F : DFr CM → LS} (hF : TrD c F) (φ : DFr CM) :
    (F φ).1.heap.ready = φ.H.ready ∧ (F φ).1.heap.broken = φ.H.broken ∧ (F φ).1.heap.timers = φ.H.timers ∧
      (F φ).1.fibers = [φ.g, c] ∧ (F φ).1.fib.id = 0 ∧ (F φ).1.fib.outcome = none := by
  have e : F φ = setD (F φ) φ := trD_eq hF φ
  have hr : (F φ).1.heap.ready = φ.H.ready := congrArg (fun s : LS => s.1.heap.ready) e
  exact ⟨hr, (hF.2.2 φ).1, (hF.2.2 φ).2.1, (hF.2.2 φ).2.2, (hF.2.1 φ).2.1, (hF.2.1 φ).2.2⟩

theorem yield_D {c : Fiber CM} {F : DFr CM → LS} (hF : TrD c F) (φ : DFr CM) :
    finFibers (yieldX (F φ)) = [pauseEntry (F φ), c] ∧
      (yieldX (F φ)).heap = { (F φ).1.heap with ready := (F φ).1.heap.ready ++ [.fiber 0] } := by
  obtain ⟨-, -, -, hfs, hid, -⟩ := trD_fields hF φ
  rw [finFibers_yieldX, yieldX_heap, hid, hfs]
  exact ⟨rfl, rfl⟩

theorem yield_A {F : AFr CM → LS} (hF : TrA F) (u : AFr CM) :
    finFibers (yieldX (F u)) = [pauseEntry (F u)] ∧
      (yieldX (F u)).heap = { (F u).1.heap with ready := (F u).1.heap.ready ++ [.fiber 0] } := by
  have hfs : (F u).1.fibers = [u.g] := by rw [trA_eq hF u]; rfl
  rw [finFibers_yieldX, yieldX_heap, (hF.2 u).2.1, hfs]
  exact ⟨rfl, rfl⟩

theorem rlb_nil : RLb [] false false := ⟨List.nodup_nil, by simp, by simp, by simp⟩

theorem rlb_r0 : RLb [.fiber 0] true false := by
  have := rlb_append0 rlb_nil; simpa using this

section
variable {HI : Harness} {o : Nat} {Sp : List (Nat × Nat × Val) × Bool} {ss : List Val} (I : ChildI HI o Sp ss) (io : IO)

/-- Facts of a position after the join. -/
theorem ppos_fields {V : DFr CM → LS} {φ : DFr CM} (hV : PPos I V φ) :
    (V φ).1.heap.ready = φ.H.ready ∧ (V φ).1.heap.broken = φ.H.broken ∧ (V φ).1.heap.timers = φ.H.timers ∧
      (V φ).1.fibers = [φ.g, childDone] := by
  rcases pnorm I V φ hV with ⟨V', φ', e, -, ht, -, hg, h1, h2, h3, -⟩ | ⟨H, e, -, -, h1, h2, h3⟩
  · obtain ⟨a1, a2, a3, a4, -, -⟩ := trD_fields ht φ'
    rw [e]
    exact ⟨a1.trans h1, a2.trans h2, a3.trans h3, by rw [a4, hg]⟩
  · rw [e]; exact ⟨h1, h2, h3, rfl⟩

theorem yield_rb (k : RK) (w : RFr CM) (b1 : Bool) (hh : HOK w.H) (hl : RLb w.H.ready false b1)
    (hc : CL I w.c w.H b1) (hp : ProtoL k w.c.callbacks w.H) :
    (yieldX (rS HI o k w)).heap.broken = none ∧ Idle I io (finFibers (yieldX (rS HI o k w))) (yieldX (rS HI o k w)).heap := by
  obtain ⟨e1, e2⟩ := yield_R (rS_trR HI o k) w
  rw [e1, e2]
  refine ⟨hh.1, .b _ _ _ true b1 hh (rlb_append0 hl) (cl_root' I hc ⟨rfl, rfl, rfl⟩ (fun _ h => h)) ?_⟩
  exact .paused k w _ _ (protoL_keep hp (rootKeep_refl _ _ rfl))

end

section
variable {HI : Harness} {o : Nat} {Sp : List (Nat × Nat × Val) × Bool} {ss : List Val} (I : ChildI HI o Sp ss) (io : IO)

/-- The frame of the root right after the fork. -/
def w0 (rt : ResumeTag) (g : Fiber CM) : RFr CM :=
  ⟨rt, g, HI.N.childNew o (ss) [], { refs := I.sv [], ready := [.fiber 1] }⟩

theorem jStart_eq (rt : ResumeTag) (g : Fiber CM) :
    HI.N.jStartL o rt g (ss) (I.sv []) = rS HI o .j0 (w0 I rt g) := rfl

theorem w0_facts (rt : ResumeTag) (g : Fiber CM) :
    HOK (w0 I rt g).H ∧ RLb (w0 I rt g).H.ready false true ∧ CL I (w0 I rt g).c (w0 I rt g).H true ∧
      ProtoL .j0 (w0 I rt g).c.callbacks (w0 I rt g).H := by
  refine ⟨⟨rfl, rfl, Nat.le_refl _⟩, ?_, .new [] _ rfl rfl, rfl⟩
  have := rlb_append1 (b0 := false) rlb_nil; exact this

theorem yield_cb (U : CFr CM → LS) (w : CFr CM) (g c0 : Fiber CM) (b0 : Bool) (hp : I.CP U w)
    (hfs : w.fs = [g, c0]) (hh : HOK (U w).1.heap) (hl : RLb (U w).1.heap.ready b0 false)
    (hb : RB (HI := HI) (o := o) g w.cbs (U w).1.heap b0) :
    (yieldX (U w)).heap.broken = none ∧ Idle I io (finFibers (yieldX (U w))) (yieldX (U w)).heap := by
  have htr := I.trc U w hp
  obtain ⟨e1, e2⟩ := yield_C htr w
  rw [e1, e2, hfs]
  refine ⟨hh.1, ?_⟩
  have hcb : (pauseEntry (U w)).callbacks = w.cbs := trC_cbs htr w
  have hc : CL I (pauseEntry (U w)) { (U w).1.heap with ready := (U w).1.heap.ready ++ [.fiber 1] } true := by
    have := CL.paused (I := I) U w (pauseEntry (U w)).callbacks
      { (U w).1.heap with ready := (U w).1.heap.ready ++ [.fiber 1] } hp
      ((ownC_self_iff _ _).mpr ⟨rfl, rfl, rfl⟩) (fun _ h => h)
    rwa [fiber_cbs_eta (pauseEntry (U w))] at this
  refine .b g _ _ b0 true hh (rlb_append1 hl) hc ?_
  rw [hcb]
  exact rb_child hb (rootKeep_refl _ _ rfl)

theorem run_yield {x : Exec CM} {t : IO} (hr : Run I io x t) (ht : t ≠ .endFiber) :
    (yieldX (x, t)).heap.broken = none ∧ Idle I io (finFibers (yieldX (x, t))) (yieldX (x, t)).heap := by
  cases hr with
  | a V u hon =>
    have e : ((V u).1, (V u).2) = V u := rfl
    rw [e]
    rcases onF_next hon with rfl | ⟨htr, -, -, -⟩
    · obtain ⟨a, b, c, d⟩ := w0_facts I u.rt u.g
      have := yield_rb I io .j0 (w0 I u.rt u.g) true a b c d
      rwa [← jStart_eq] at this
    · obtain ⟨e1, e2⟩ := yield_A htr.1 u
      rw [e1, e2, (htr.2 u).1]
      exact ⟨(htr.2 u).2, .a V u hon htr⟩
  | rb k w b1 hh hl hc hp => exact yield_rb I io k w b1 hh hl hc hp
  | jp8 => exact absurd rfl ht
  | cb U w g c0 b0 hp hfs hh hl hb => exact yield_cb I io U w g c0 b0 hp hfs hh hl hb
  | cblk X g c0 b0 hs => exact absurd hs ht
  | cdone s g c0 b0 hs => exact absurd hs ht
  | rc k w q hc hh hrd hp hf =>
    obtain ⟨e1, e2⟩ := yield_R (rS_trR HI o k) w
    have e : ((rS HI o k w).1, (rS HI o k w).2) = rS HI o k w := rfl
    rw [e, e1, e2, hc, hrd]
    refine ⟨hh.1, .c _ _ true hh rlb_r0 (.paused k w _ q (protoD_keep hp rfl) hf)⟩
  | p V φ hV hh hrd =>
    have e : ((V φ).1, (V φ).2) = V φ := rfl
    rw [e]
    rcases pnorm I V φ hV with ⟨V', φ', e', hV', htr, -, -, h1, h2, h3, -⟩ | ⟨H, e', -⟩
    · rw [e']
      obtain ⟨e1, e2⟩ := yield_D htr φ'
      obtain ⟨a1, a2, a3, -, -, -⟩ := trD_fields htr φ'
      rw [e1, e2, a1, h1, hrd]
      refine ⟨by rw [a2, h2]; exact hh.1, .c _ _ true ⟨by rw [a2, h2]; exact hh.1, by rw [a3, h3]; exact hh.2⟩
        rlb_r0 (.pp V' φ' _ hV' htr rfl)⟩
    · rw [e'] at ht; exact absurd rfl ht
  | pend => exact absurd rfl ht

end

/-! ## One iteration -/

theorem ne_end_of_mstep {env : UserEnv} {s t : LS} (h : MStep {} cmm env s t) : s.2 ≠ .endFiber := by
  intro e; have := h.1; rw [e] at this; cases this

section
variable {HI : Harness} {o : Nat} {Sp : List (Nat × Nat × Val) × Bool} {ss : List Val} (I : ChildI HI o Sp ss) (io : IO)

abbrev GR (res : StepResult CM) : Prop := GoodRes (Run I io) (Idle I io) res

theorem step_rb (k : RK) (w : RFr CM) (b1 : Bool) (hh : HOK w.H) (hl : RLb w.H.ready false b1)
    (hc : CL I w.c w.H b1) (hp : ProtoL k w.c.callbacks w.H) (c a : Nat) :
    GR I io (step {} cmm HI.env true ⟨(rS HI o k w).1, (rS HI o k w).2, c, a, false⟩) := by
  have hy := yield_rb I io k w b1 hh hl hc hp
  rcases rstep_live HI o k w (cl_outcome I hc) hp hh.2.2 with
    ⟨k', H', c', hms, hcc, hp', h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨ci, hd, rfl, hcell, hcb, hd1, hms⟩
  · refine MultiFiber.goodRes_of_mStep hms ?_ ?_ hy c a
    · refine Run.rb k' ⟨w.rt, w.g, c', H'⟩ b1 ⟨by rw [h5]; exact hh.1, by rw [h6]; exact hh.2.1,
        Nat.le_trans hh.2.2 h7⟩ (by simp only; rw [h4]; exact hl) ?_ hp'
      exact cl_root I hc (cchg_ex hcc) ⟨h1, h2, h3⟩ h8
    · rw [trR_heap (rS_trR HI o k'), h5]; exact hh.1
  · refine MultiFiber.goodRes_of_mStep hms
      (Run.jp8 w.rt w.H w.g w.c ci hd b1 hh hl hc hcb hd1 hcell) hh.1 hy c a

theorem step_jp8 (rt : ResumeTag) (H : Heap) (g c : Fiber CM) (ci hd : Nat) (b1 : Bool) (hh : HOK H)
    (hl : RLb H.ready false b1) (hc : CL I c H b1) (hcb : c.callbacks = [(hd, .join ci)]) (hd1 : 1 ≤ hd)
    (hcell : H.conts[ci]? = some cell0) (n a : Nat) :
    GR I io (step {} cmm HI.env true ⟨(HI.N.jp8 o rt H [g, c] ci hd).1, (HI.N.jp8 o rt H [g, c] ci hd).2, n, a, false⟩) := by
  rw [show (HI.N.jp8 o rt H [g, c] ci hd).2 = .endFiber from rfl, step_end_none HI.env _ _ _ rfl]
  refine ⟨hh.1, ?_⟩
  show Idle I io [HI.N.rootWaitG o rt ci hd, c] { H with conts := H.conts.set ci cellWait }
  refine .b _ _ _ false b1 hh hl (cl_root' I hc ⟨rfl, rfl, rfl⟩ (rootChg_set H ci _ hcell)) ?_
  exact .wait rt ci hd _ _ hcb hd1 (getElem?_set_eq hcell)

theorem fib_cede_eta (f : Fiber CM) : { f with resumeTag := .cedeR, callbacks := f.callbacks } =
    { f with resumeTag := .cedeR } := by cases f; rfl

theorem step_cb (U : CFr CM → LS) (w : CFr CM) (g c0 : Fiber CM) (b0 : Bool) (hp : I.CP U w)
    (hfs : w.fs = [g, c0]) (hh : HOK (U w).1.heap) (hl : RLb (U w).1.heap.ready b0 false)
    (hb : RB (HI := HI) (o := o) g w.cbs (U w).1.heap b0) (n a : Nat) :
    GR I io (step {} cmm HI.env true ⟨(U w).1, (U w).2, n, a, false⟩) := by
  have hy := yield_cb I io U w g c0 b0 hp hfs hh hl hb
  have htr := I.trc U w hp
  have hfib : (U w).1.fibers = [g, c0] := by rw [trC_fibers htr w, hfs]
  have hcbs : (U w).1.fib.callbacks = w.cbs := trC_cbs htr w
  have hid : (U w).1.fib.id = 1 := (htr.2 w).2.1
  have hout : (U w).1.fib.outcome = none := (htr.2 w).2.2
  rcases I.cls U w hp with ⟨U', w', hms, hp', e1, e2, e3, e4, e5, e6, e7⟩ | ⟨hmc, hcf⟩ |
      ⟨X, hms, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ | ⟨hend, hev, hfl⟩ | ⟨q, w1, e, hbk, hok⟩
  · -- a step to a position
    refine MultiFiber.goodRes_of_mStep hms ?_ (by rw [e4]; exact hh.1) hy n a
    have htr' := I.trc U' w' hp'
    have hfs' : w'.fs = [g, c0] := by rw [← trC_fibers htr' w', e1, hfib]
    have hcbs' : w'.cbs = w.cbs := by rw [← trC_cbs htr' w', e2, hcbs]
    refine Run.cb U' w' g c0 b0 hp' hfs' ⟨by rw [e4]; exact hh.1, by rw [e5]; exact hh.2.1,
      Nat.le_trans hh.2.2 e6⟩ (by rw [e3]; exact hl) ?_
    rw [hcbs']
    exact rb_child hb e7
  · -- a cede
    refine MultiFiber.goodRes_of_mCStep hmc ?_ hy n a
    rw [finFibers_cedeX, cedeX_heap, hfib, hid]
    refine ⟨hh.1, .b g _ _ b0 true hh (rlb_append1 hl) ?_ ?_⟩
    · have := CL.ceded (I := I) (U w) (U w).1.fib.callbacks
        { (U w).1.heap with ready := (U w).1.heap.ready ++ [.fiber 1] } ⟨hmc, hcf⟩ hout
        ((ownC_self_iff _ _).mpr ⟨rfl, rfl, rfl⟩) (fun _ h => h)
      rwa [fib_cede_eta] at this
    · show RB (HI := HI) (o := o) g (U w).1.fib.callbacks _ b0
      rw [hcbs]
      exact rb_child hb (rootKeep_refl _ _ rfl)
  · -- a step to a suspended state
    refine MultiFiber.goodRes_of_mStep hms ?_ (by rw [x7]; exact hh.1) hy n a
    refine Run.cblk X g c0 b0 x1 x2 x3 (by rw [x4, hfib]) ⟨by rw [x7]; exact hh.1, by rw [x8]; exact hh.2.1,
      Nat.le_trans hh.2.2 x9⟩ (by rw [x6]; exact hl) ?_ x11 x12
    rw [x5, hcbs]
    exact rb_child hb x10
  · -- a block
    have e : ((U w).1, (U w).2) = ((U w).1, IO.endFiber) := by rw [hend]
    rw [show (U w).2 = .endFiber from hend, step_end_none HI.env _ _ _ hout]
    refine ⟨hh.1, ?_⟩
    show Idle I io ((U w).1.fibers.set (U w).1.fib.id (U w).1.fib) (U w).1.heap
    rw [hfib, hid]
    refine .b g _ _ b0 false hh hl (.blocked _ _ hout hev hfl) ?_
    rw [hcbs]; exact hb
  · -- the end of the script
    obtain ⟨rt1, cbs1, fs1, H1⟩ := w1
    have ef : fs1 = [g, c0] := by rw [← hfib, e]; rfl
    have ec : cbs1 = w.cbs := by rw [← hcbs, e]; rfl
    have eh : (U w).1.heap = { H1 with refs := I.sv q } := by rw [e]; rfl
    rw [eh] at hh hl hb hbk
    rw [← ec] at hb
    subst ef
    rw [e]
    cases hb with
    | paused k w2 cbs h hpl =>
      cases k with
      | j0 | j1 | j2 =>
        simp only [ProtoL] at hpl; subst hpl
        refine MultiFiber.goodRes_of_mStep (HI.end_none o (I.sv q) rt1 _ H1) ?_ hh.1 (by rw [← e]; exact hy) n a
        refine Run.cdone (doneL (I.sv q) H1 _) _ c0 true rfl rfl rfl ⟨hh.1, hh.2.1⟩ hl
          (.paused _ w2 _ q ?_ ⟨hbk, rfl, hok⟩)
        exact trivial
      | j3 ci | j4 ci =>
        obtain ⟨hpl, -⟩ := hpl; subst hpl
        refine MultiFiber.goodRes_of_mStep (HI.end_none o (I.sv q) rt1 _ H1) ?_ hh.1 (by rw [← e]; exact hy) n a
        refine Run.cdone (doneL (I.sv q) H1 _) _ c0 true rfl rfl rfl ⟨hh.1, hh.2.1⟩ hl
          (.paused _ w2 _ q ?_ ⟨hbk, rfl, hok⟩)
        exact trivial
      | j5 ci hd | j6 ci hd | j7 ci hd =>
        obtain ⟨hpl, hd1, hcell⟩ := hpl; subst hpl
        obtain ⟨hd', rfl⟩ : ∃ hd', hd = hd' + 1 := ⟨hd - 1, by omega⟩
        refine MultiFiber.goodRes_of_mStep (HI.end_init o (I.sv q) hd' ci rt1 _ H1 hcell) ?_ hh.1
          (by rw [← e]; exact hy) n a
        exact Run.cdone _ _ c0 true rfl rfl rfl ⟨hh.1, hh.2.1⟩ hl
          (.paused _ w2 _ q (getElem?_set_eq hcell) ⟨hbk, rfl, hok⟩)
    | wait rt ci hd cbs h he hd1 hw =>
      subst he
      obtain ⟨hd', rfl⟩ : ∃ hd', hd = hd' + 1 := ⟨hd - 1, by omega⟩
      refine MultiFiber.goodRes_of_mStep (HI.end_wait o o (I.sv q) hd' ci (hd' + 1) rt1 rt c0 H1 hw) ?_ hh.1
        (by rw [← e]; exact hy) n a
      exact Run.cdone _ _ c0 true rfl rfl rfl ⟨hh.1, hh.2.1⟩ (rlb_append0 hl) (.woken rt ci (hd' + 1) _ q ⟨hbk, rfl, hok⟩)

theorem step_cblk (X : LS) (g c0 : Fiber CM) (b0 : Bool) (hs : X.2 = .endFiber) (hout : X.1.fib.outcome = none)
    (hid : X.1.fib.id = 1) (hfs : X.1.fibers = [g, c0]) (hh : HOK X.1.heap) (hl : RLb X.1.heap.ready b0 false)
    (hb : RB (HI := HI) (o := o) g X.1.fib.callbacks X.1.heap b0) (hev : evs X.1.heap.out = Sp.1)
    (hfl : Sp.2 = true) (n a : Nat) : GR I io (step {} cmm HI.env true ⟨X.1, X.2, n, a, false⟩) := by
  rw [hs, step_end_none HI.env _ _ _ hout]
  refine ⟨hh.1, ?_⟩
  show Idle I io (X.1.fibers.set X.1.fib.id X.1.fib) X.1.heap
  rw [hfs, hid]
  exact .b g _ _ b0 false hh hl (.blocked _ _ hout hev hfl) hb

theorem step_cdone (s : LS) (g c0 : Fiber CM) (b0 : Bool) (hs : s.2 = .endFiber) (hf : s.1.fib = childDone)
    (hfs : s.1.fibers = [g, c0]) (hh : HOK2 s.1.heap) (hl : RLb s.1.heap.ready b0 false) (hc : RC I g s.1.heap b0)
    (n a : Nat) : GR I io (step {} cmm HI.env true ⟨s.1, s.2, n, a, false⟩) := by
  rw [hs, step_end_some HI.env _ _ _ (.succeeded .unit) (by rw [hf]; rfl)]
  refine ⟨hh.1, ?_⟩
  show Idle I io (s.1.fibers.set s.1.fib.id s.1.fib) s.1.heap
  rw [hfs, hf]
  exact .c g _ b0 hh hl hc

theorem step_pend (H : Heap) (g : Fiber CM) (hev : evs H.out = Sp.1)
    (hfl : Sp.2 = false) (hh : HOK2 H) (hrd : H.ready = []) (n a : Nat) :
    GR I io (step {} cmm HI.env true ⟨(rootEnd H [g, childDone]).1, (rootEnd H [g, childDone]).2, n, a, false⟩) := by
  rw [show (rootEnd H [g, childDone]).2 = .endFiber from rfl, step_end_some HI.env _ _ _ (.succeeded .unit) rfl]
  refine ⟨hh.1, ?_⟩
  show Idle I io [rootDone, childDone] H
  have hl : RLb H.ready false false := by rw [hrd]; exact rlb_nil
  exact .c _ _ false hh hl (.done H hev hfl)

theorem step_p (V : DFr CM → LS) (φ : DFr CM) (hV : PPos I V φ) (hh : HOK2 φ.H) (hrd : φ.H.ready = [])
    (n a : Nat) : GR I io (step {} cmm HI.env true ⟨(V φ).1, (V φ).2, n, a, false⟩) := by
  rcases pnorm I V φ hV with ⟨V', φ', e, hV', htr, -, -, h1, h2, h3, V'', hms, hV''⟩ |
      ⟨H, e, hev, hfl, h1, h2, h3⟩
  · have hy := run_yield I io (Run.p V φ hV hh hrd) (by rw [e]; exact ne_end_of_mstep hms)
    have e' : ((V φ).1, (V φ).2) = V' φ' := e
    rw [e'] at hy
    rw [show (V φ).1 = (V' φ').1 by rw [e], show (V φ).2 = (V' φ').2 by rw [e]]
    have hh' : HOK2 φ'.H := ⟨by rw [h2]; exact hh.1, by rw [h3]; exact hh.2⟩
    have hrd' : φ'.H.ready = [] := by rw [h1]; exact hrd
    refine MultiFiber.goodRes_of_mStep hms (Run.p V'' φ' hV'' hh' hrd') ?_ hy n a
    rw [(ppos_fields I hV'').2.1]; exact hh'.1
  · rw [show (V φ).1 = (rootEnd H [φ.g, childDone]).1 by rw [e],
      show (V φ).2 = (rootEnd H [φ.g, childDone]).2 by rw [e]]
    exact step_pend I io H φ.g hev hfl ⟨by rw [h2]; exact hh.1, by rw [h3]; exact hh.2⟩ (by rw [h1]; exact hrd) n a

theorem step_rc (k : RK) (w : RFr CM) (q : List Val) (hc : w.c = childDone) (hh : HOK2 w.H) (hrd : w.H.ready = [])
    (hp : ProtoD k w.H) (hf : FinK I q w.H) (n a : Nat) :
    GR I io (step {} cmm HI.env true ⟨(rS HI o k w).1, (rS HI o k w).2, n, a, false⟩) := by
  obtain ⟨rt, g, c, H⟩ := w
  simp only at hc hh hrd hp hf
  subst hc
  rcases rstep_done HI o k ⟨rt, g, childDone, H⟩ hp with ⟨k', H', hms, hp', h1, h2, h3, h4, h5, h6, -, -⟩ |
      rfl | ⟨ci, rfl⟩ | ⟨ci, hd, rfl⟩
  · have hy := run_yield I io (Run.rc k ⟨rt, g, childDone, H⟩ q rfl hh hrd hp hf) (ne_end_of_mstep hms)
    refine MultiFiber.goodRes_of_mStep hms
      (Run.rc k' ⟨rt, g, childDone, H'⟩ q rfl ⟨by rw [h5]; exact hh.1, by rw [h6]; exact hh.2⟩
        (by rw [h4]; exact hrd) hp' ?_) ?_ hy n a
    · obtain ⟨b, rr, ok⟩ := hf
      exact ⟨by simp only; rw [h1]; exact b, by simp only; rw [h2]; exact rr, ok⟩
    · rw [trR_heap (rS_trR HI o k'), h5]; exact hh.1
  · exact step_p I io (HI.N.j0D o childDone) ⟨rt, g, H⟩ ⟨q, _, _, _, _, _, .j0d, onF_start (dseg_chain I (DSeg.j0d (q := q))), trivial, hf⟩
      hh hrd n a
  · exact step_p I io (fun φ => HI.N.jp4 o φ.rt φ.H [φ.g, childDone] ci) ⟨rt, g, H⟩
      ⟨q, _, _, _, _, _, .jp4d ci, onF_start (dseg_chain I (DSeg.jp4d (q := q) ci)), trivial, hf⟩ hh hrd n a
  · exact step_p I io (fun φ => HI.N.jp7 o φ.rt φ.H [φ.g, childDone] ci hd) ⟨rt, g, H⟩
      ⟨q, _, _, _, _, _, .jp7d ci hd, onF_start (dseg_chain I (DSeg.jp7d (q := q) ci hd)), hp, hf⟩ hh hrd n a

theorem step_a (V : AFr CM → LS) (u : AFr CM) (hon : OnA I io V) (n a : Nat) :
    GR I io (step {} cmm HI.env true ⟨(V u).1, (V u).2, n, a, false⟩) := by
  rcases onF_next hon with rfl | ⟨htr, V', hst, hon'⟩
  · obtain ⟨h1, h2, h3, h4⟩ := w0_facts I u.rt u.g
    have := step_rb I io .j0 (w0 I u.rt u.g) true h1 h2 h3 h4 n a
    rwa [← jStart_eq] at this
  · have hms := hst u trivial
    have hy := run_yield I io (Run.a V u hon) (ne_end_of_mstep hms)
    refine MultiFiber.goodRes_of_mStep hms (Run.a V' u hon') ?_ hy n a
    rcases onF_next hon' with rfl | ⟨htr', -⟩
    · rfl
    · exact (htr'.2 u).2

theorem run_step {x : Exec CM} {t : IO} (hr : Run I io x t) (n a : Nat) :
    GR I io (step {} cmm HI.env true ⟨x, t, n, a, false⟩) := by
  cases hr with
  | a V u hon => exact step_a I io V u hon n a
  | rb k w b1 hh hl hc hp => exact step_rb I io k w b1 hh hl hc hp n a
  | jp8 rt H g c ci hd b1 hh hl hc hcb hd1 hcell => exact step_jp8 I io rt H g c ci hd b1 hh hl hc hcb hd1 hcell n a
  | cb U w g c0 b0 hp hfs hh hl hb => exact step_cb I io U w g c0 b0 hp hfs hh hl hb n a
  | cblk X g c0 b0 hs hout hid hfs hh hl hb hev hfl => exact step_cblk I io X g c0 b0 hs hout hid hfs hh hl hb hev hfl n a
  | cdone s g c0 b0 hs hf hfs hh hl hc => exact step_cdone I io s g c0 b0 hs hf hfs hh hl hc n a
  | rc k w q hc hh hrd hp hf => exact step_rc I io k w q hc hh hrd hp hf n a
  | p V φ hV hh hrd => exact step_p I io V φ hV hh hrd n a
  | pend H g hev hfl hh hrd => exact step_pend I io H g hev hfl hh hrd n a

end

/-! ## `run()` of a ready fiber, halts, and the schedule lemma -/

section
variable {HI : Harness} {o : Nat} {Sp : List (Nat × Nat × Val) × Bool} {ss : List Val} (I : ChildI HI o Sp ss) (io : IO)

/-- The statement of `SeqSpec` for one run. -/
def QQ (Sp : List (Nat × Nat × Val) × Bool) (ob : Obs) : Prop :=
  evs ob.out = Sp.1 ∧
    ob.summary = (if Sp.2 then .blocked else .done (.succeeded .unit))

/-- `QQ` gives the statement of `SeqSpec` for one run (`events` from `evs`: no spec tag is `8`). -/
theorem qq_seq {r : Rule} {s₀ : List Op} {ob : Obs} (h : QQ (specRun r [] s₀) ob) :
    events ob.out = (specRun r [] s₀).1 ∧
      ob.summary = (if (specRun r [] s₀).2 then .blocked else .done (.succeeded .unit)) :=
  ⟨events_of_evs h.1 (fun e he => Nat.ne_of_lt (specRun_tag_lt r s₀ [] e he)), h.2⟩

theorem heap_ready_eta (H : Heap) : ({ H with ready := H.ready } : Heap) = H := rfl

theorem resume_b (g c : Fiber CM) (h : Heap) (b0 b1 : Bool) (hh : HOK h) (hl : RLb h.ready b0 b1)
    (hc : CL I c h b1) (hb : RB (HI := HI) (o := o) g c.callbacks h b0) (i : Nat) (hi : i < h.ready.length) :
    ∃ j f, h.ready[i] = .fiber j ∧ [g, c][j]? = some f ∧
      GR I io (resume {} cmm HI.env { fib := f, heap := { h with ready := h.ready.eraseIdx i }, fibers := [g, c] }) := by
  have hh' : HOK { h with ready := h.ready.eraseIdx i } := hh
  rcases rlb_erase hl i hi with ⟨e, hb0, hl'⟩ | ⟨e, hb1, hl'⟩
  · refine ⟨0, g, e, rfl, ?_⟩
    cases hb with
    | wait => cases hb0
    | paused k w0 cbs _ hpl =>
      rw [trR_resume {} cmm HI.env (rS_trR HI o k) w0]
      refine ⟨rfl, (by show (rS HI o k _).1.heap.broken = none; rw [trR_heap (rS_trR HI o k)]; exact hh.1), Run.rb k ⟨.autoCedeR, _, c, _⟩ b1 hh' hl' ?_ (protoL_keep hpl (rootKeep_refl _ _ rfl))⟩
      exact cl_root' I hc ⟨rfl, rfl, rfl⟩ (fun _ h => h)
  · refine ⟨1, c, e, rfl, ?_⟩
    cases hc with
    | blocked => cases hb1
    | new cbs _ ho hr =>
      rw [childNew_resume HI.N HI.env o _ cbs { h with ready := h.ready.eraseIdx i } _ (I.sv []) hr]
      refine ⟨rfl, hh.1, Run.cb _ ⟨.execR, cbs, _, _⟩ g _ b0 (I.init cbs _ _ ho) rfl hh' hl' ?_⟩
      exact rb_child hb (rootKeep_refl _ _ rfl)
    | paused U w cbs _ hp hown hrc =>
      have htr := I.trc U w hp
      have hown' : ownC (U w).1.heap { h with ready := h.ready.eraseIdx i } = { h with ready := h.ready.eraseIdx i } :=
        ownC_keep hown ⟨rfl, rfl, rfl⟩
      rw [trC_resume {} cmm HI.env htr w cbs _ _ hown']
      have hheap := trC_heap_at htr w .autoCedeR cbs [g, { pauseEntry (U w) with callbacks := cbs }] _ hown'
      have hrc' : RootChg w.H { h with ready := h.ready.eraseIdx i } :=
        fun j hj => hrc j (by rw [trC_conts htr w]; exact hj)
      refine ⟨rfl, by rw [hheap]; exact hh.1, Run.cb U _ g _ b0 (I.frame U w _ _ _ _ hp hrc') rfl
        (by rw [hheap]; exact hh') (by rw [hheap]; exact hl') ?_⟩
      rw [hheap]
      exact rb_child hb (rootKeep_refl _ _ rfl)
    | ceded s cbs _ hcd ho hown hrc =>
      obtain ⟨U', w', hres, hp', hheap, hfib, hcb⟩ :=
        hcd.2 cbs [g, { s.1.fib with resumeTag := .cedeR, callbacks := cbs }] { h with ready := h.ready.eraseIdx i }
          (ownC_keep hown ⟨rfl, rfl, rfl⟩) (fun j hj => hrc j hj)
      change GR I io (resume {} cmm HI.env (cedeEntry s cbs _ _))
      rw [hres]
      have htr' := I.trc U' w' hp'
      have hfs' : w'.fs = [g, { s.1.fib with resumeTag := .cedeR, callbacks := cbs }] := by
        rw [← trC_fibers htr' w', hfib]
      have hcbs' : w'.cbs = cbs := by rw [← trC_cbs htr' w', hcb]
      refine ⟨rfl, by rw [hheap]; exact hh.1, Run.cb U' w' g _ b0 hp' hfs' (by rw [hheap]; exact hh')
        (by rw [hheap]; exact hl') ?_⟩
      rw [hheap, hcbs']
      exact rb_child hb (rootKeep_refl _ _ rfl)

theorem resume_c (g : Fiber CM) (h : Heap) (b0 : Bool) (hh : HOK2 h) (hl : RLb h.ready b0 false)
    (hc : RC I g h b0) (hout : g.outcome = none) (i : Nat) (hi : i < h.ready.length) :
    ∃ j f, h.ready[i] = .fiber j ∧ [g, childDone][j]? = some f ∧
      GR I io (resume {} cmm HI.env { fib := f, heap := { h with ready := h.ready.eraseIdx i }, fibers := [g, childDone] }) := by
  have hh' : HOK2 { h with ready := h.ready.eraseIdx i } := hh
  rcases rlb_erase hl i hi with ⟨e, hb0, hl'⟩ | ⟨e, hb1, hl'⟩
  · refine ⟨0, g, e, rfl, ?_⟩
    have hrd : h.ready.eraseIdx i = [] := rlb_ff hl'
    cases hc with
    | done => cases hout
    | paused k w0 _ q hpd hf =>
      rw [trR_resume {} cmm HI.env (rS_trR HI o k) w0]
      exact ⟨rfl, (by show (rS HI o k _).1.heap.broken = none; rw [trR_heap (rS_trR HI o k)]; exact hh.1),
        Run.rc k ⟨.autoCedeR, _, childDone, _⟩ q rfl hh' hrd (protoD_keep hpd rfl) hf⟩
    | woken rt ci hd _ q hf =>
      rw [HI.woken_resume o rt ci hd _ _ _]
      refine ⟨rfl, hh.1, Run.p (HI.N.jnD o childDone) ⟨.asyncContinueSuccessfulR, _, hJoined _ (Val.ocSucceeded .unit)⟩
        ⟨q, _, _, _, _, _, DSeg.jnc (q := q), onF_start (dseg_chain I (DSeg.jnc (q := q))), trivial,
          ⟨_, rfl, hf.1, hf.2.1, hf.2.2⟩⟩ hh' hrd⟩
    | pp V φ _ hV htr he =>
      have e2 : ({ h with ready := h.ready.eraseIdx i } : Heap) =
          { (V φ).1.heap with ready := h.ready.eraseIdx i } := by
        conv => lhs; rw [he]
      rw [e2, trD_resume HI.env htr φ]
      obtain ⟨a1, a2, a3, -, -, -⟩ := trD_fields htr φ
      have hb : φ.H.broken = none := by
        have := hh.1; rw [he] at this; rw [← a2]; exact this
      have ht : φ.H.timers = [] := by
        have := hh.2; rw [he] at this; rw [← a3]; exact this
      obtain ⟨q, P, S, T, J, n, hs, hon, hP, hJ⟩ := hV
      obtain ⟨hP', hJ'⟩ := dseg_frame I hs φ .autoCedeR (pauseEntry (V φ)) (h.ready.eraseIdx i) hP hJ
      have hbr := (trD_fields htr ⟨.autoCedeR, pauseEntry (V φ), { φ.H with ready := h.ready.eraseIdx i }⟩).2.1
      exact ⟨rfl, by rw [hbr]; exact hb, Run.p V _ ⟨q, P, S, T, J, n, hs, hon, hP', hJ'⟩ ⟨hb, ht⟩ hrd⟩
  · cases hb1

theorem idle_resume (fs : List (Fiber CM)) (h : Heap) (hid : Idle I io fs h) (hout : (fs[0]?).bind (·.outcome) = none)
    (hst : FA0H HI (fun w => rootStart w.rt w.g io)
      (fun w => HI.N.jStartL o w.rt w.g (ss) (I.sv []))) (i : Nat) (hi : i < h.ready.length) :
    ∃ j f, h.ready[i] = .fiber j ∧ fs[j]? = some f ∧
      GR I io (resume {} cmm HI.env { fib := f, heap := { h with ready := h.ready.eraseIdx i }, fibers := fs }) := by
  cases hid with
  | init =>
    obtain rfl : i = 0 := by simp at hi; omega
    refine ⟨0, _, rfl, rfl, ?_⟩
    rw [show ({ ({ refs := [], ready := [.fiber 0] } : Heap) with ready := ([Task.fiber 0]).eraseIdx 0 } : Heap) =
      { refs := [], ready := [] } from rfl, init_resume HI.env io]
    exact ⟨rfl, rfl, Run.a (fun w => rootStart w.rt w.g io) ⟨.execR, _⟩ (onF_start hst)⟩
  | a V u hon htr =>
    obtain rfl : i = 0 := by simp at hi; omega
    refine ⟨0, _, rfl, rfl, ?_⟩
    have hrd := (htr.2 u).1
    have e1 : ({ ({ (V u).1.heap with ready := [.fiber 0] } : Heap) with ready := ([Task.fiber 0]).eraseIdx 0 } : Heap) =
        { (V u).1.heap with ready := [] } := rfl
    rw [e1, trA_resume {} cmm HI.env htr.1 u [] (pauseEntry (V u))]
    have hheap : (V ⟨.autoCedeR, pauseEntry (V u)⟩).1.heap = (V u).1.heap :=
      (congrArg (fun s : LS => s.1.heap) (htr.1.1 u ⟨.autoCedeR, pauseEntry (V u)⟩)).trans rfl
    have e2 : ({ (V ⟨.autoCedeR, pauseEntry (V u)⟩).1 with heap := { (V u).1.heap with ready := [] } } : Exec CM) =
        (V ⟨.autoCedeR, pauseEntry (V u)⟩).1 := by
      rw [← hrd, heap_ready_eta (V u).1.heap, ← hheap]
    rw [e2]
    refine ⟨rfl, ?_, Run.a V _ hon⟩
    rw [hheap]; exact (htr.2 u).2
  | b g c h b0 b1 hh hl hc hb => exact resume_b I io g c h b0 b1 hh hl hc hb i hi
  | c g h b0 hh hl hc => exact resume_c I io g h b0 hh hl hc hout i hi

theorem idle_done (fs : List (Fiber CM)) (h : Heap) (hid : Idle I io fs h) (oc : Outcome)
    (hout : (fs[0]?).bind (·.outcome) = some oc) : QQ Sp (obsOf (.done oc) h) := by
  cases hid with
  | init => cases hout
  | a V u hon htr =>
    have : (pauseEntry (V u)).outcome = none := (htr.1.2 u).2.2
    simp [this] at hout
  | b g c h b0 b1 hh hl hc hb =>
    have := rb_outcome hb
    simp [this] at hout
  | c g h b0 hh hl hc =>
    cases hc with
    | paused k w0 _ q =>
      have : (pauseEntry (rS HI o k w0)).outcome = none := ((rS_trR HI o k).2 w0).2.2
      simp [this] at hout
    | woken => cases hout
    | pp V φ _ hV htr =>
      have : (pauseEntry (V φ)).outcome = none := (htr.2.1 φ).2.2
      simp [this] at hout
    | done _ hev hfl =>
      simp only [List.getElem?_cons_zero, Option.bind_some] at hout
      cases hout
      exact ⟨hev, by simp [obsOf, hfl]⟩

theorem idle_blocked (fs : List (Fiber CM)) (h : Heap) (hid : Idle I io fs h)
    (hout : (fs[0]?).bind (·.outcome) = none) (hrd : h.ready = []) :
    h.timers = [] ∧ QQ Sp (obsOf .blocked h) := by
  cases hid with
  | init => cases hrd
  | a V u hon htr => cases hrd
  | b g c h b0 b1 hh hl hc hb =>
    obtain ⟨rfl, rfl⟩ := rlb_nil_iff hl hrd
    cases hc with
    | blocked _ _ _ hev hfl => exact ⟨hh.2.1, hev, by simp [obsOf, hfl]⟩
  | c g h b0 hh hl hc =>
    obtain ⟨rfl, -⟩ := rlb_nil_iff hl hrd
    cases hc
    cases hout

/-- The obligations of `MultiFiber.Spec`. -/
def theSpec (hst : FA0H HI (fun w => rootStart w.rt w.g io)
      (fun w => HI.N.jStartL o w.rt w.g (ss) (I.sv []))) :
    Spec {} cmm HI.env (QQ Sp) io where
  run := Run I io
  idle := Idle I io
  init := .init
  step := fun _ _ h n a => run_step I io h n a
  preempt := fun _ _ h ht => (run_yield I io h ht).2
  resume := fun fs h hid hout i hi => idle_resume I io fs h hid hout hst i hi
  done := fun fs h hid oc hout => idle_done I io fs h hid oc hout
  blocked := fun fs h hid hout hrd => idle_blocked I io fs h hid hout hrd

/-- **The coupling theorem.** For a kind with a child interface and a root start chain, every
observation of the harness meets the sequential specification. -/
theorem outcomes_of_child (hst : FA0H HI (fun w => rootStart w.rt w.g io)
      (fun w => HI.N.jStartL o w.rt w.g (ss) (I.sv []))) :
    ∀ ob, outcomesP {} cmm HI.env io ob → QQ Sp ob :=
  MultiFiber.outcomes_of_spec (theSpec I io hst)

end

end CatsEffectInLean.Proofs.Phase8.QueueConcCore
