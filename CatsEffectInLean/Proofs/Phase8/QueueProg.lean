import CatsEffectInLean.Proofs.Phase8.QueueProgPos
import CatsEffectInLean.Proofs.Phase8.MultiFiberProg

/-!
# Progress of the Queue harness: a halting run exists (Phase 8 batch 8.13, track Q8)

`exists_run_of_child`: for a kind with a child interface built by `mkChildI` from a dispatcher
(track Q6, `QueueConcChild`) and a root start chain, the harness `rootIO k [s] [] (.join [0])`
has a run that halts, and its observation meets the sequential specification (`QQ`).

Method: `MultiFiberProg.exists_obs_of_prog` with ranked states for one schedule:

1. the root runs alone: its start chain (rank `(4, d, 0)`), the fork, the join protocol up to
   the suspended `contGet` (rank `(3, kIdx k, 0)`, then `(3, 0, 0)`);
2. the child runs alone (the root waits): each position has the rank `(2, n, d)` of `CPR`
   (segment rank, steps to the segment's end); a `cede` resumes at a smaller segment rank;
3. the child blocks (rank `(1, 0, 3)`, then the blocked halt `(0, 0, 0)`) or ends and wakes the
   root (rank `(1, 0, 2)`, woken root `(1, 0, 1)`);
4. the root joins and drains (rank `(0, n, d)` of `PPosR`), then ends (`(0, 0, 0)`).

An auto-yield keeps the rank; the schedule then runs the same fiber again. Each ranked state is
also a state of the coupling invariant of track Q6 (`Run`, `Idle`), so the halt meets `QQ`.
-/

namespace CatsEffectInLean.Proofs.Phase8.QueueProg

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Proofs.Phase8.MSymRun
open CatsEffectInLean.Proofs.Phase8.SeqEnv CatsEffectInLean.Proofs.Phase8.QueueChild
open CatsEffectInLean.Proofs.Phase8.FamChain CatsEffectInLean.Proofs.Phase8.FamFrame
open CatsEffectInLean.Proofs.Phase8.QueueFam CatsEffectInLean.Proofs.Phase8.QueueFam2
open CatsEffectInLean.Proofs.Phase8.QueueFam3 CatsEffectInLean.Proofs.Phase8.QueueSpecSteps
open CatsEffectInLean.Proofs.Phase8.QueueFamL CatsEffectInLean.Proofs.Phase8.QueueConcCore
open CatsEffectInLean.Proofs.Phase8.QueueConcChild CatsEffectInLean.Proofs.Phase8.QueueProgPos
open CatsEffectInLean.Proofs.Phase8.MultiFiber (MStep MCStep GoodRes finFibers Spec)
open CatsEffectInLean.Proofs.Phase8.MultiFiberProg
open CatsEffectInLean.Proofs.Phase8.QueueHI (qHI)
open CatsEffectInLean.Proofs.Phase8.SingleFiber (LState yieldX cedeX obsOf)
open CatsEffectInLean.Proofs.Phase8.QueueSegs (jp1 jp2 jp3 jp4 jp5 jp6 jp7 jp8 cell0 cellRes cellWait
  rootWaitG childNew childDone rootDone hJoined)
open CatsEffectInLean.Proofs.Phase8.JoinRoot (rootF jn cn)

set_option autoImplicit false
set_option maxRecDepth 20000

/-! ## Ranked step results -/

abbrev GRR (runR : Rk → Exec CM → IO → Prop) (idleR : Rk → List (Fiber CM) → Heap → Prop) (r : Rk) (a : Nat)
    (res : StepResult CM) : Prop :=
  GoodResR {} runR idleR r a res

theorem rkLt_or_eq_trans {a b c : Rk} (h1 : RkLt a b ∨ a = b) (h2 : RkLt b c) : RkLt a c := by
  rcases h1 with h1 | rfl
  · exact rkLt_trans h1 h2
  · exact h2

/-- A ranked `MStep` (as `goodRes_of_mStep`): the next state has a smaller rank; the auto-yield
gives a world of rank at most `r`, and only at a low counter. -/
theorem goodResR_of_mStep {runR : Rk → Exec CM → IO → Prop} {idleR : Rk → List (Fiber CM) → Heap → Prop}
    {s t : LS} {r r' ry : Rk} (h : MS s t) (hrun : runR r' t.1 t.2) (hlt : RkLt r' r) (hbr : t.1.heap.broken = none)
    (hy : (yieldX s).heap.broken = none ∧ idleR ry (finFibers (yieldX s)) (yieldX s).heap) (hry : RkLt ry r ∨ ry = r)
    (c a : Nat) : GRR runR idleR r a (step {} cmm (envOfG qG) true ⟨s.1, s.2, c, a, false⟩) := by
  obtain ⟨hend, hcan, hd⟩ := h
  have hsf : shouldFinalize cmm s.1.fib = false := by simp [shouldFinalize, hcan]
  unfold step
  split
  · rename_i heq; simp only at heq; simp [heq, SingleFiber.isEndIO] at hend
  · simp only [Loop.flush, Bool.false_eq_true, ite_false, ite_self, hsf]
    split
    · split
      · rename_i h1 h2
        refine ⟨hy.1, ry, hy.2, ?_⟩
        rcases hry with hry | rfl
        · exact .inl hry
        · refine .inr ⟨rfl, ?_⟩
          show a ≤ 512
          omega
      · obtain ⟨k, hk⟩ := hd _ _ _ _; rw [hk]; exact ⟨rfl, hbr, r', hlt, hrun⟩
    · obtain ⟨k, hk⟩ := hd _ _ _ _; rw [hk]; exact ⟨rfl, hbr, r', hlt, hrun⟩

/-- A ranked `cede` (as `goodRes_of_mCStep`). -/
theorem goodResR_of_mCStep {runR : Rk → Exec CM → IO → Prop} {idleR : Rk → List (Fiber CM) → Heap → Prop}
    {s : LS} {r rc ry : Rk} (h : MCStep s)
    (hc : (cedeX s).heap.broken = none ∧ idleR rc (finFibers (cedeX s)) (cedeX s).heap) (hrc : RkLt rc r)
    (hy : (yieldX s).heap.broken = none ∧ idleR ry (finFibers (yieldX s)) (yieldX s).heap) (hry : RkLt ry r ∨ ry = r)
    (c a : Nat) : GRR runR idleR r a (step {} cmm (envOfG qG) true ⟨s.1, s.2, c, a, false⟩) := by
  obtain ⟨hcur, hcan⟩ := h
  have hsf : shouldFinalize cmm s.1.fib = false := by simp [shouldFinalize, hcan]
  simp only [yieldX, hcur] at hy
  rw [hcur]
  unfold step
  simp only [Loop.flush, Bool.false_eq_true, ite_false, ite_self, hsf]
  split
  · split
    · rename_i h1 h2
      refine ⟨hy.1, ry, hy.2, ?_⟩
      rcases hry with hry | rfl
      · exact .inl hry
      · refine .inr ⟨rfl, ?_⟩
        show a ≤ 512
        omega
    · exact ⟨hc.1, rc, hc.2, .inl hrc⟩
  · exact ⟨hc.1, rc, hc.2, .inl hrc⟩

theorem goodResR_mono {runR : Rk → Exec CM → IO → Prop} {idleR : Rk → List (Fiber CM) → Heap → Prop}
    {r r2 : Rk} {a : Nat} {res : StepResult CM} (hlt : RkLt r r2) (h : GRR runR idleR r a res) :
    GRR runR idleR r2 a res := by
  cases res with
  | «continue» l => obtain ⟨h1, h2, r', h3, h4⟩ := h; exact ⟨h1, h2, r', rkLt_trans h3 hlt, h4⟩
  | yielded x =>
    obtain ⟨h1, r', h2, h3⟩ := h
    refine ⟨h1, r', h2, .inl ?_⟩
    rcases h3 with h3 | ⟨rfl, -⟩
    · exact rkLt_trans h3 hlt
    · exact hlt
  | suspended x => obtain ⟨h1, r', h2, h3⟩ := h; exact ⟨h1, r', h2, rkLt_trans h3 hlt⟩
  | done _ x => obtain ⟨h1, r', h2, h3⟩ := h; exact ⟨h1, r', h2, rkLt_trans h3 hlt⟩
  | fatal _ _ | uncaught _ _ | aborted _ _ => exact h.elim

/-! ## The join positions with a rank -/

/-- The rank of a join position: it goes down by one at each root step. -/
def kIdx : RK → Nat
  | .j0 => 8
  | .j1 => 7
  | .j2 => 6
  | .j3 _ => 5
  | .j4 _ => 4
  | .j5 _ _ => 3
  | .j6 _ _ => 2
  | .j7 _ _ => 1

/-- One root step while the child is live, with ranks (as `rstep_live`). -/
theorem rstep_liveR (o : Nat) (k : RK) (w : RFr CM) (hc : w.c.outcome = none)
    (hp : ProtoL k w.c.callbacks w.H) (hh : 1 ≤ w.H.handles) :
    (∃ k' H' c', MS (rS qHI o k w) (rS qHI o k' ⟨w.rt, w.g, c', H'⟩) ∧ CChg w.c c' ∧ ProtoL k' c'.callbacks H' ∧
      RootStep w.H H' ∧ kIdx k' < kIdx k) ∨
    (∃ ci hd, k = .j7 ci hd ∧ w.H.conts[ci]? = some cell0 ∧ w.c.callbacks = [(hd, .join ci)] ∧ 1 ≤ hd ∧
      MS (rS qHI o k w) (jp8 o w.rt w.H [w.g, w.c] ci hd)) := by
  obtain ⟨rt, g, c, H⟩ := w
  cases k with
  | j0 => exact .inl ⟨.j1, H, c, j0_jp1_M o rt g c H hc, .inl rfl, hp, RootStep.refl H, by simp [kIdx]⟩
  | j1 => exact .inl ⟨.j2, H, c, jp1_jp2_M o rt H _, .inl rfl, hp, RootStep.refl H, by simp [kIdx]⟩
  | j2 => exact .inl ⟨.j3 H.conts.length, _, c, jp2_jp3_M o rt H _, .inl rfl,
      ⟨hp, getElem?_append_cell _ _⟩, rootStep_append H _, by simp [kIdx]⟩
  | j3 ci => exact .inl ⟨.j4 ci, H, c, jp3_jp4_M o rt H _ ci, .inl rfl, hp, RootStep.refl H, by simp [kIdx]⟩
  | j4 ci =>
    obtain ⟨hcb, hcell⟩ := hp
    refine .inl ⟨.j5 ci H.handles, _, _, jp4_jp5_M o rt H g c ci hc, .inr ⟨_, rfl⟩, ?_, rootStep_handle H,
      by simp [kIdx]⟩
    simp only at hcb
    exact ⟨by simp [hcb], hh, hcell⟩
  | j5 ci hd => exact .inl ⟨.j6 ci hd, H, c, jp5_jp6_M o rt H _ ci hd, .inl rfl, hp, RootStep.refl H, by simp [kIdx]⟩
  | j6 ci hd => exact .inl ⟨.j7 ci hd, H, c, jp6_jp7_M o rt H _ ci hd, .inl rfl, hp, RootStep.refl H, by simp [kIdx]⟩
  | j7 ci hd => exact .inr ⟨ci, hd, rfl, hp.2.2, hp.1, hp.2.1, jp7_jp8_M o rt H _ ci hd hp.2.2⟩

/-! ## The ranked states of the chosen schedule -/

section
variable {o : Nat} {r : Rule} {s₀ : List Op} (I : ChildI qHI o (specRun r [] s₀) (s₀.map Op.toVal)) (io : IO)

/-- The new child entry and its heap facts. -/
def NewC (c : Fiber CM) (h : Heap) : Prop :=
  ∃ cbs, c = childNew o (s₀.map Op.toVal) cbs ∧ h.out = [] ∧ h.refs = I.sv []

theorem cl_of_newC {c : Fiber CM} {h : Heap} (hn : NewC I c h) : CL I c h true := by
  obtain ⟨cbs, rfl, ho, hr⟩ := hn
  exact .new cbs h ho hr

theorem newC_root {c c' : Fiber CM} {h h' : Heap} (hn : NewC I c h) (hcc : CChg c c') (he : OwnEq h h') :
    NewC I c' h' := by
  obtain ⟨cbs, rfl, ho, hr⟩ := hn
  rcases hcc with rfl | ⟨x, rfl⟩
  · exact ⟨cbs, rfl, he.1.trans ho, he.2.1.trans hr⟩
  · exact ⟨x :: cbs, rfl, he.1.trans ho, he.2.1.trans hr⟩

/-- The child entry while the root waits, with the child's rank. -/
inductive CLR : Nat → Nat → Fiber CM → Heap → Prop
  | new (cbs : List (Nat × OutcomeCb)) (h : Heap) : h.out = [] → h.refs = I.sv [] →
      CLR (5 * s₀.length) 1 (childNew o (s₀.map Op.toVal) cbs) h
  | paused (U : CFr CM → LS) (w : CFr CM) (cbs : List (Nat × OutcomeCb)) (h : Heap) (n d : Nat) :
      CPR o r s₀ I.sv I.Ok n d U w → ownC (U w).1.heap h = h → RootChg (U w).1.heap h →
      CLR n d { pauseEntry (U w) with callbacks := cbs } h
  | ceded (s : LS) (cbs : List (Nat × OutcomeCb)) (h : Heap) (m : Nat) : CedeOKR o r s₀ I.sv I.Ok m s →
      s.1.fib.outcome = none → ownC s.1.heap h = h → RootChg s.1.heap h →
      CLR m 1 { s.1.fib with resumeTag := .cedeR, callbacks := cbs } h

variable {I}

theorem cedeOK_lift (hcp : ∀ U w, CP o r s₀ I.sv I.Ok U w → I.CP U w) {s : LS} (h : CedeOK qHI (CP o r s₀ I.sv I.Ok) s) :
    CedeOK qHI I.CP s := by
  refine ⟨h.1, fun cbs fs hp hown hrc => ?_⟩
  obtain ⟨U', w', e, hc, h1, h2, h3⟩ := h.2 cbs fs hp hown hrc
  exact ⟨U', w', e, hcp _ _ hc, h1, h2, h3⟩

theorem cl_of_clr (hcp : ∀ U w, CP o r s₀ I.sv I.Ok U w → I.CP U w) {n d : Nat} {c : Fiber CM} {h : Heap}
    (hc : CLR I n d c h) : CL I c h true := by
  cases hc with
  | new cbs h ho hr => exact .new cbs h ho hr
  | paused U w cbs h n d hp hown hrc => exact .paused U w cbs h (hcp _ _ (cp_of_cpr hp)) hown hrc
  | ceded s cbs h m hcd ho hown hrc => exact .ceded s cbs h (cedeOK_lift hcp (cedeOK_of_R hcd)) ho hown hrc

variable (I)

/-- The start chain of the root with the steps to its end. -/
abbrev OnAN (V : AFr CM → LS) (d : Nat) : Prop :=
  OnFN (TrA0 (M := CM)) (fun _ => True) (fun w => QueueSegs.rootStart w.rt w.g io) V
    (fun w => jStartL o w.rt w.g (s₀.map Op.toVal) (I.sv [])) d

/-- The ranked running states of the chosen schedule. -/
inductive RunR : Rk → Exec CM → IO → Prop
  | a (V : AFr CM → LS) (u : AFr CM) (d : Nat) : OnAN I io V d → RunR (4, d, 0) (V u).1 (V u).2
  | rb (k : RK) (w : RFr CM) : HOK w.H → RLb w.H.ready false true → NewC I w.c w.H →
      ProtoL k w.c.callbacks w.H → RunR (3, kIdx k, 0) (rS qHI o k w).1 (rS qHI o k w).2
  | jp8 (rt : ResumeTag) (H : Heap) (g c : Fiber CM) (ci hd : Nat) : HOK H → RLb H.ready false true →
      NewC I c H → c.callbacks = [(hd, .join ci)] → 1 ≤ hd → H.conts[ci]? = some cell0 →
      RunR (3, 0, 0) (jp8 o rt H [g, c] ci hd).1 (jp8 o rt H [g, c] ci hd).2
  | cb (U : CFr CM → LS) (w : CFr CM) (g c0 : Fiber CM) (n d : Nat) : CPR o r s₀ I.sv I.Ok n d U w →
      w.fs = [g, c0] → HOK (U w).1.heap → RLb (U w).1.heap.ready false false →
      RB (HI := qHI) (o := o) g w.cbs (U w).1.heap false → RunR (2, n, d) (U w).1 (U w).2
  | cblk (X : LS) (g c0 : Fiber CM) : X.2 = .endFiber → X.1.fib.outcome = none → X.1.fib.id = 1 →
      X.1.fibers = [g, c0] → HOK X.1.heap → RLb X.1.heap.ready false false →
      RB (HI := qHI) (o := o) g X.1.fib.callbacks X.1.heap false →
      evs X.1.heap.out = (specRun r [] s₀).1 → (specRun r [] s₀).2 = true → RunR (1, 0, 3) X.1 X.2
  | cdone (s : LS) (c0 : Fiber CM) (rt : ResumeTag) (ci hd : Nat) (q : List Val) : s.2 = .endFiber →
      s.1.fib = childDone → s.1.fibers = [rootWokenG o rt ci hd (Val.ocSucceeded .unit), c0] →
      HOK2 s.1.heap → RLb s.1.heap.ready true false → FinK I q s.1.heap → RunR (1, 0, 2) s.1 s.2
  | p (V : DFr CM → LS) (φ : DFr CM) (n d : Nat) : PPosR I n d V φ → HOK2 φ.H → φ.H.ready = [] →
      RunR (0, n, d) (V φ).1 (V φ).2

/-- The ranked worlds of the chosen schedule. -/
inductive IdleR : Rk → List (Fiber CM) → Heap → Prop
  | init : IdleR (5, 0, 0) [Fiber.new cmm 0 .unit 0 io (some .root)] { refs := [], ready := [.fiber 0] }
  | a (V : AFr CM → LS) (u : AFr CM) (d : Nat) : OnAN I io V d → TrA0 V →
      IdleR (4, d, 0) [pauseEntry (V u)] { (V u).1.heap with ready := [.fiber 0] }
  | rb (k : RK) (w0 : RFr CM) (c : Fiber CM) (h : Heap) : HOK h → RLb h.ready true true → NewC I c h →
      ProtoL k c.callbacks h → IdleR (3, kIdx k, 0) [pauseEntry (rS qHI o k w0), c] h
  | cw (g c : Fiber CM) (h : Heap) (n d : Nat) : HOK h → RLb h.ready false true → CLR I n d c h →
      RB (HI := qHI) (o := o) g c.callbacks h false → IdleR (2, n, d) [g, c] h
  | blk (g c : Fiber CM) (h : Heap) : HOK h → RLb h.ready false false → c.outcome = none →
      evs h.out = (specRun r [] s₀).1 → (specRun r [] s₀).2 = true → RB (HI := qHI) (o := o) g c.callbacks h false →
      IdleR (0, 0, 0) [g, c] h
  | woken (rt : ResumeTag) (ci hd : Nat) (h : Heap) (q : List Val) : HOK2 h → RLb h.ready true false →
      FinK I q h → IdleR (1, 0, 1) [rootWokenG o rt ci hd (Val.ocSucceeded .unit), childDone] h
  | pp (V : DFr CM → LS) (φ : DFr CM) (h : Heap) (n d : Nat) : HOK2 h → RLb h.ready true false →
      PPosR I n d V φ → TrD childDone V → h = { (V φ).1.heap with ready := h.ready } →
      IdleR (0, n, d) [pauseEntry (V φ), childDone] h
  | done (h : Heap) : HOK2 h → RLb h.ready false false → evs h.out = (specRun r [] s₀).1 →
      (specRun r [] s₀).2 = false → IdleR (0, 0, 0) [rootDone, childDone] h

variable {I io}

theorem run_ofR (hcp : ∀ U w, CP o r s₀ I.sv I.Ok U w → I.CP U w) {rk : Rk} {x : Exec CM} {t : IO}
    (h : RunR I io rk x t) : Run I io x t := by
  cases h with
  | a V u d hon => exact .a V u (onFN_onF hon)
  | rb k w hh hl hn hp => exact .rb k w true hh hl (cl_of_newC I hn) hp
  | jp8 rt H g c ci hd hh hl hn hcb hd1 hcell => exact .jp8 rt H g c ci hd true hh hl (cl_of_newC I hn) hcb hd1 hcell
  | cb U w g c0 n d hp hfs hh hl hb => exact .cb U w g c0 false (hcp _ _ (cp_of_cpr hp)) hfs hh hl hb
  | cblk X g c0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact .cblk X g c0 false h1 h2 h3 h4 h5 h6 h7 h8 h9
  | cdone s c0 rt ci hd q h1 h2 h3 h4 h5 h6 => exact .cdone s _ c0 true h1 h2 h3 h4 h5 (.woken rt ci hd _ q h6)
  | p V φ n d hV hh hrd => exact .p V φ (ppos_of_r I hV) hh hrd

theorem idle_ofR (hcp : ∀ U w, CP o r s₀ I.sv I.Ok U w → I.CP U w) {rk : Rk} {fs : List (Fiber CM)} {h : Heap}
    (hi : IdleR I io rk fs h) : Idle I io fs h := by
  cases hi with
  | init => exact .init
  | a V u d hon htr => exact .a V u (onFN_onF hon) htr
  | rb k w0 c h hh hl hn hp => exact .b _ c h true true hh hl (cl_of_newC I hn) (.paused k w0 _ h hp)
  | cw g c h n d hh hl hc hb => exact .b g c h false true hh hl (cl_of_clr hcp hc) hb
  | blk g c h hh hl ho hev hfl hb => exact .b g c h false false hh hl (.blocked c h ho hev hfl) hb
  | woken rt ci hd h q hh hl hf => exact .c _ h true hh hl (.woken rt ci hd h q hf)
  | pp V φ h n d hh hl hV htr he => exact .c _ h true hh hl (.pp V φ h (ppos_of_r I hV) htr he)
  | done h hh hl hev hfl => exact .c _ h false hh hl (.done h hev hfl)

/-! ## Yields with ranks -/

theorem yieldR_rb (k : RK) (w : RFr CM) (hh : HOK w.H) (hl : RLb w.H.ready false true)
    (hn : NewC I w.c w.H) (hp : ProtoL k w.c.callbacks w.H) :
    (yieldX (rS qHI o k w)).heap.broken = none ∧
      IdleR I io (3, kIdx k, 0) (finFibers (yieldX (rS qHI o k w))) (yieldX (rS qHI o k w)).heap := by
  obtain ⟨e1, e2⟩ := yield_R (rS_trR qHI o k) w
  rw [e1, e2]
  refine ⟨hh.1, .rb k w w.c _ hh (rlb_append0 hl) ?_ (protoL_keep hp (rootKeep_refl _ _ rfl))⟩
  obtain ⟨cbs, e, ho, hr⟩ := hn
  exact ⟨cbs, e, ho, hr⟩

theorem yieldR_cb (U : CFr CM → LS) (w : CFr CM) (g c0 : Fiber CM) (n d : Nat) (hp : CPR o r s₀ I.sv I.Ok n d U w)
    (hfs : w.fs = [g, c0]) (hh : HOK (U w).1.heap) (hl : RLb (U w).1.heap.ready false false)
    (hb : RB (HI := qHI) (o := o) g w.cbs (U w).1.heap false) :
    (yieldX (U w)).heap.broken = none ∧ IdleR I io (2, n, d) (finFibers (yieldX (U w))) (yieldX (U w)).heap := by
  have htr := cpr_trC hp
  obtain ⟨e1, e2⟩ := yield_C htr w
  rw [e1, e2, hfs]
  refine ⟨hh.1, ?_⟩
  have hcb : (pauseEntry (U w)).callbacks = w.cbs := trC_cbs htr w
  have hc : CLR I n d (pauseEntry (U w)) { (U w).1.heap with ready := (U w).1.heap.ready ++ [.fiber 1] } := by
    have := CLR.paused (I := I) U w (pauseEntry (U w)).callbacks
      { (U w).1.heap with ready := (U w).1.heap.ready ++ [.fiber 1] } n d hp
      ((ownC_self_iff _ _).mpr ⟨rfl, rfl, rfl⟩) (fun _ h => h)
    rwa [fiber_cbs_eta (pauseEntry (U w))] at this
  refine .cw g _ _ n d hh (rlb_append1 hl) hc ?_
  rw [hcb]
  exact rb_child hb (rootKeep_refl _ _ rfl)

/-! ## One iteration of each ranked running state -/

theorem stepR_rb (k : RK) (w : RFr CM) (hh : HOK w.H) (hl : RLb w.H.ready false true)
    (hn : NewC I w.c w.H) (hp : ProtoL k w.c.callbacks w.H) (c a : Nat) :
    GRR (RunR I io) (IdleR I io) (3, kIdx k, 0) a (step {} cmm (envOfG qG) true ⟨(rS qHI o k w).1, (rS qHI o k w).2, c, a, false⟩) := by
  have hy := yieldR_rb (io := io) k w hh hl hn hp
  have hcout : w.c.outcome = none := by obtain ⟨cbs, e, -⟩ := hn; rw [e]; rfl
  rcases rstep_liveR o k w hcout hp hh.2.2 with
    ⟨k', H', c', hms, hcc, hp', ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hk⟩ | ⟨ci, hd, rfl, hcell, hcb, hd1, hms⟩
  · refine goodResR_of_mStep (r' := (3, kIdx k', 0)) hms ?_ (rkLt_mid _ _ _ hk) ?_ hy (.inr rfl) c a
    · exact RunR.rb k' ⟨w.rt, w.g, c', H'⟩ ⟨by rw [h5]; exact hh.1, by rw [h6]; exact hh.2.1,
        Nat.le_trans hh.2.2 h7⟩ (by simp only; rw [h4]; exact hl) (newC_root I hn hcc ⟨h1, h2, h3⟩) hp'
    · rw [trR_heap (rS_trR qHI o k'), h5]; exact hh.1
  · exact goodResR_of_mStep hms (RunR.jp8 w.rt w.H w.g w.c ci hd hh hl hn hcb hd1 hcell)
      (rkLt_mid _ _ _ (by simp [kIdx])) hh.1 hy (.inr rfl) c a

theorem stepR_jp8 (rt : ResumeTag) (H : Heap) (g c : Fiber CM) (ci hd : Nat) (hh : HOK H)
    (hl : RLb H.ready false true) (hn : NewC I c H) (hcb : c.callbacks = [(hd, .join ci)]) (hd1 : 1 ≤ hd)
    (hcell : H.conts[ci]? = some cell0) (n a : Nat) :
    GRR (RunR I io) (IdleR I io) (3, 0, 0) a
      (step {} cmm (envOfG qG) true ⟨(jp8 o rt H [g, c] ci hd).1, (jp8 o rt H [g, c] ci hd).2, n, a, false⟩) := by
  rw [show (jp8 o rt H [g, c] ci hd).2 = .endFiber from rfl, step_end_none (envOfG qG) _ _ _ rfl]
  refine ⟨hh.1, (2, 5 * s₀.length, 1), ?_, rkLt_left _ _ (by omega)⟩
  show IdleR I io _ [rootWaitG o rt ci hd, c] { H with conts := H.conts.set ci cellWait }
  obtain ⟨cbs, rfl, ho, hr⟩ := hn
  refine .cw _ _ _ _ _ hh hl (.new cbs _ ho hr) ?_
  exact .wait rt ci hd _ _ hcb hd1 (getElem?_set_eq hcell)

theorem stepR_cb (hdp : Disp o r I.sv I.Ok) (U : CFr CM → LS) (w : CFr CM) (g c0 : Fiber CM) (n d : Nat)
    (hp : CPR o r s₀ I.sv I.Ok n d U w) (hfs : w.fs = [g, c0]) (hh : HOK (U w).1.heap)
    (hl : RLb (U w).1.heap.ready false false) (hb : RB (HI := qHI) (o := o) g w.cbs (U w).1.heap false) (c a : Nat) :
    GRR (RunR I io) (IdleR I io) (2, n, d) a (step {} cmm (envOfG qG) true ⟨(U w).1, (U w).2, c, a, false⟩) := by
  have hy := yieldR_cb (io := io) U w g c0 n d hp hfs hh hl hb
  have htr := cpr_trC hp
  have hfib : (U w).1.fibers = [g, c0] := by rw [trC_fibers htr w, hfs]
  have hcbs : (U w).1.fib.callbacks = w.cbs := trC_cbs htr w
  have hid : (U w).1.fib.id = 1 := (htr.2 w).2.1
  have hout : (U w).1.fib.outcome = none := (htr.2 w).2.2
  rcases cnormR hdp U w n d hp with ⟨U', w', n', d', hms, hp', ⟨e1, e2, e3, e4, e5, e6, e7⟩, hlt⟩ | ⟨m, hm, hcR⟩ |
      ⟨X, hms, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12⟩ | ⟨hend, hev, hfl⟩ | ⟨q, w1, e, hbk, hok⟩
  · -- a step to a position
    refine goodResR_of_mStep (r' := (2, n', d')) hms ?_
      (by rcases hlt with h | ⟨rfl, h⟩; exact rkLt_mid _ _ _ h; exact rkLt_right _ _ h)
      (by rw [e4]; exact hh.1) hy (.inr rfl) c a
    have htr' := cpr_trC hp'
    have hfs' : w'.fs = [g, c0] := by rw [← trC_fibers htr' w', e1, hfib]
    have hcbs' : w'.cbs = w.cbs := by rw [← trC_cbs htr' w', e2, hcbs]
    refine RunR.cb U' w' g c0 n' d' hp' hfs' ⟨by rw [e4]; exact hh.1, by rw [e5]; exact hh.2.1,
      Nat.le_trans hh.2.2 e6⟩ (by rw [e3]; exact hl) ?_
    rw [hcbs']
    exact rb_child hb e7
  · -- a cede
    refine goodResR_of_mCStep (rc := (2, m, 1)) hcR.1 ?_ (rkLt_mid _ _ _ hm) hy (.inr rfl) c a
    rw [finFibers_cedeX, cedeX_heap, hfib, hid]
    refine ⟨hh.1, .cw g _ _ m 1 hh (rlb_append1 hl) ?_ ?_⟩
    · have := CLR.ceded (I := I) (U w) (U w).1.fib.callbacks
        { (U w).1.heap with ready := (U w).1.heap.ready ++ [.fiber 1] } m hcR hout
        ((ownC_self_iff _ _).mpr ⟨rfl, rfl, rfl⟩) (fun _ h => h)
      rwa [fib_cede_eta] at this
    · show RB (HI := qHI) (o := o) g (U w).1.fib.callbacks _ false
      rw [hcbs]
      exact rb_child hb (rootKeep_refl _ _ rfl)
  · -- a step to a suspended state
    refine goodResR_of_mStep (r' := (1, 0, 3)) hms ?_ (rkLt_left _ _ (by omega)) (by rw [x7]; exact hh.1) hy (.inr rfl) c a
    refine RunR.cblk X g c0 x1 x2 x3 (by rw [x4, hfib]) ⟨by rw [x7]; exact hh.1, by rw [x8]; exact hh.2.1,
      Nat.le_trans hh.2.2 x9⟩ (by rw [x6]; exact hl) ?_ x11 x12
    rw [x5, hcbs]
    exact rb_child hb x10
  · -- a block
    rw [show (U w).2 = .endFiber from hend, step_end_none (envOfG qG) _ _ _ hout]
    refine ⟨hh.1, (0, 0, 0), ?_, rkLt_left _ _ (by omega)⟩
    show IdleR I io _ ((U w).1.fibers.set (U w).1.fib.id (U w).1.fib) (U w).1.heap
    rw [hfib, hid]
    refine .blk g _ _ hh hl hout hev hfl ?_
    rw [hcbs]; exact hb
  · -- the end of the script: the root waits
    obtain ⟨rt1, cbs1, fs1, H1⟩ := w1
    have ef : fs1 = [g, c0] := by rw [← hfib, e]; rfl
    have ec : cbs1 = w.cbs := by rw [← hcbs, e]; rfl
    have eh : (U w).1.heap = { H1 with refs := I.sv q } := by rw [e]; rfl
    rw [eh] at hh hl hb hbk
    rw [← ec] at hb
    subst ef
    rw [e]
    cases hb with
    | wait rt ci hd cbs h he hd1 hw =>
      subst he
      obtain ⟨hd', rfl⟩ : ∃ hd', hd = hd' + 1 := ⟨hd - 1, by omega⟩
      refine goodResR_of_mStep (r' := (1, 0, 2)) (end_wait_L o o (I.sv q) hd' ci (hd' + 1) rt1 rt c0 H1 hw) ?_
        (rkLt_left _ _ (by omega)) hh.1 (by have hy2 := hy; rw [e] at hy2; exact hy2) (.inr rfl) c a
      exact RunR.cdone _ c0 rt ci (hd' + 1) q rfl rfl rfl ⟨hh.1, hh.2.1⟩ (rlb_append0 hl) ⟨hbk, rfl, hok⟩

theorem stepR_cblk (X : LS) (g c0 : Fiber CM) (hs : X.2 = .endFiber) (hout : X.1.fib.outcome = none)
    (hid : X.1.fib.id = 1) (hfs : X.1.fibers = [g, c0]) (hh : HOK X.1.heap) (hl : RLb X.1.heap.ready false false)
    (hb : RB (HI := qHI) (o := o) g X.1.fib.callbacks X.1.heap false) (hev : evs X.1.heap.out = (specRun r [] s₀).1)
    (hfl : (specRun r [] s₀).2 = true) (n a : Nat) :
    GRR (RunR I io) (IdleR I io) (1, 0, 3) a (step {} cmm (envOfG qG) true ⟨X.1, X.2, n, a, false⟩) := by
  rw [hs, step_end_none (envOfG qG) _ _ _ hout]
  refine ⟨hh.1, (0, 0, 0), ?_, rkLt_left _ _ (by omega)⟩
  show IdleR I io _ (X.1.fibers.set X.1.fib.id X.1.fib) X.1.heap
  rw [hfs, hid]
  exact .blk g _ _ hh hl hout hev hfl hb

theorem stepR_cdone (s : LS) (c0 : Fiber CM) (rt : ResumeTag) (ci hd : Nat) (q : List Val) (hs : s.2 = .endFiber)
    (hf : s.1.fib = childDone) (hfs : s.1.fibers = [rootWokenG o rt ci hd (Val.ocSucceeded .unit), c0])
    (hh : HOK2 s.1.heap) (hl : RLb s.1.heap.ready true false) (hk : FinK I q s.1.heap) (n a : Nat) :
    GRR (RunR I io) (IdleR I io) (1, 0, 2) a (step {} cmm (envOfG qG) true ⟨s.1, s.2, n, a, false⟩) := by
  rw [hs, step_end_some (envOfG qG) _ _ _ (.succeeded .unit) (by rw [hf]; rfl)]
  refine ⟨hh.1, (1, 0, 1), ?_, rkLt_right _ _ (by omega)⟩
  show IdleR I io _ (s.1.fibers.set s.1.fib.id s.1.fib) s.1.heap
  rw [hfs, hf]
  exact .woken rt ci hd _ q hh hl hk

theorem stepR_p (V : DFr CM → LS) (φ : DFr CM) (n d : Nat) (hV : PPosR I n d V φ) (hh : HOK2 φ.H)
    (hrd : φ.H.ready = []) (c a : Nat) :
    GRR (RunR I io) (IdleR I io) (0, n, d) a (step {} cmm (envOfG qG) true ⟨(V φ).1, (V φ).2, c, a, false⟩) := by
  rcases pnormR I V φ n d hV with ⟨V', φ', n', d', e, hV', htr, -, -, h1, h2, h3, hle, V'', d'', hms, hV'', hlt⟩ |
      ⟨H, e, hev, hfl, h1, h2, h3⟩
  · have hh' : HOK2 φ'.H := ⟨by rw [h2]; exact hh.1, by rw [h3]; exact hh.2⟩
    have hrd' : φ'.H.ready = [] := by rw [h1]; exact hrd
    have hy : (yieldX (V' φ')).heap.broken = none ∧
        IdleR I io (0, n', d') (finFibers (yieldX (V' φ'))) (yieldX (V' φ')).heap := by
      obtain ⟨e1, e2⟩ := yield_D htr φ'
      obtain ⟨a1, a2, a3, -, -, -⟩ := trD_fields htr φ'
      rw [e1, e2, a1, hrd']
      exact ⟨by rw [a2]; exact hh'.1, .pp V' φ' _ n' d' ⟨by rw [a2]; exact hh'.1, by rw [a3]; exact hh'.2⟩
        rlb_r0 hV' htr rfl⟩
    rw [show (V φ).1 = (V' φ').1 by rw [e], show (V φ).2 = (V' φ').2 by rw [e]]
    refine goodResR_of_mStep hms (RunR.p V'' φ' n' d'' hV'' hh' hrd') ?_ ?_ hy ?_ c a
    · rcases hle with h | ⟨rfl, h⟩
      · exact rkLt_mid _ _ _ h
      · exact rkLt_right _ _ (by omega)
    · rw [(ppos_fields I (ppos_of_r I hV'')).2.1]; exact hh'.1
    · rcases hle with hle | ⟨rfl, hle⟩
      · exact .inl (rkLt_mid _ _ _ hle)
      · rcases Nat.lt_or_eq_of_le hle with hle | rfl
        · exact .inl (rkLt_right _ _ hle)
        · exact .inr rfl
  · rw [show (V φ).1 = (rootEnd H [φ.g, childDone]).1 by rw [e],
      show (V φ).2 = (rootEnd H [φ.g, childDone]).2 by rw [e]]
    rw [show (rootEnd H [φ.g, childDone]).2 = .endFiber from rfl, step_end_some (envOfG qG) _ _ _ (.succeeded .unit) rfl]
    have hn := pposR_pos I hV
    refine ⟨by show H.broken = none; rw [h2]; exact hh.1, (0, 0, 0), ?_, rkLt_mid _ _ _ (by omega)⟩
    show IdleR I io _ [rootDone, childDone] H
    have hl : RLb H.ready false false := by rw [h1, hrd]; exact rlb_nil
    exact .done H ⟨by rw [h2]; exact hh.1, by rw [h3]; exact hh.2⟩ hl hev hfl

theorem stepR_a (V : AFr CM → LS) (u : AFr CM) (d : Nat) (hon : OnAN I io V d) (c a : Nat) :
    GRR (RunR I io) (IdleR I io) (4, d, 0) a (step {} cmm (envOfG qG) true ⟨(V u).1, (V u).2, c, a, false⟩) := by
  rcases onFN_next hon with ⟨rfl, rfl⟩ | ⟨m, rfl, htr, V', hst, hon'⟩
  · obtain ⟨h1, h2, -, h4⟩ := w0_facts I u.rt u.g
    have := stepR_rb (I := I) (io := io) .j0 (w0 I u.rt u.g) h1 h2 ⟨[], rfl, rfl, rfl⟩ h4 c a
    rw [← jStart_eq] at this
    exact goodResR_mono (rkLt_left _ _ (by omega)) this
  · have hms := hst u trivial
    have hy : (yieldX (V u)).heap.broken = none ∧
        IdleR I io (4, m + 1, 0) (finFibers (yieldX (V u))) (yieldX (V u)).heap := by
      obtain ⟨e1, e2⟩ := yield_A htr.1 u
      rw [e1, e2, (htr.2 u).1]
      exact ⟨(htr.2 u).2, .a V u (m + 1) hon htr⟩
    refine goodResR_of_mStep hms (RunR.a V' u m hon') (rkLt_mid _ _ _ (by omega)) ?_ hy (.inr rfl) c a
    rcases onFN_next hon' with ⟨-, rfl⟩ | ⟨_, -, htr', -⟩
    · rfl
    · exact (htr'.2 u).2

theorem stepR (hcp : ∀ U w, CP o r s₀ I.sv I.Ok U w → I.CP U w) (hdp : Disp o r I.sv I.Ok)
    {rk : Rk} {x : Exec CM} {t : IO} (h : RunR I io rk x t) (c a : Nat) :
    GRR (RunR I io) (IdleR I io) rk a (step {} cmm (envOfG qG) true ⟨x, t, c, a, false⟩) := by
  have _ := hcp
  cases h with
  | a V u d hon => exact stepR_a V u d hon c a
  | rb k w hh hl hn hp => exact stepR_rb k w hh hl hn hp c a
  | jp8 rt H g c' ci hd hh hl hn hcb hd1 hcell => exact stepR_jp8 rt H g c' ci hd hh hl hn hcb hd1 hcell c a
  | cb U w g c0 n d hp hfs hh hl hb => exact stepR_cb hdp U w g c0 n d hp hfs hh hl hb c a
  | cblk X g c0 h1 h2 h3 h4 h5 h6 h7 h8 h9 => exact stepR_cblk X g c0 h1 h2 h3 h4 h5 h6 h7 h8 h9 c a
  | cdone s c0 rt ci hd q h1 h2 h3 h4 h5 h6 => exact stepR_cdone s c0 rt ci hd q h1 h2 h3 h4 h5 h6 c a
  | p V φ n d hV hh hrd => exact stepR_p V φ n d hV hh hrd c a

/-! ## `run()` of the chosen ready task -/

abbrev RR (rk : Rk) (res : StepResult CM) : Prop := ResR {} (RunR I io) (IdleR I io) rk res

theorem thr_lt : ({} : Config).cancelationCheckThreshold < 1024 := by decide

theorem mem_getElem {rd : List Task} {t : Task} (h : t ∈ rd) : ∃ i, ∃ (hi : i < rd.length), rd[i] = t :=
  List.getElem_of_mem h

theorem resumeR (hok0 : I.Ok [])
    (hst : FA0 (fun w => QueueSegs.rootStart w.rt w.g io) (fun w => jStartL o w.rt w.g (s₀.map Op.toVal) (I.sv [])))
    {rk : Rk} {fs : List (Fiber CM)} {h : Heap} (hid : IdleR I io rk fs h) (hout : (fs[0]?).bind (·.outcome) = none)
    (hne : h.ready ≠ []) :
    ∃ i, ∃ (hi : i < h.ready.length), ∃ j f, h.ready[i] = .fiber j ∧ fs[j]? = some f ∧
      RR (I := I) (io := io) rk (resume {} cmm (envOfG qG) { fib := f, heap := { h with ready := h.ready.eraseIdx i }, fibers := fs }) := by
  cases hid with
  | init =>
    refine ⟨0, by simp, 0, _, rfl, rfl, ?_⟩
    rw [show ({ ({ refs := [], ready := [.fiber 0] } : Heap) with ready := ([Task.fiber 0]).eraseIdx 0 } : Heap) =
      { refs := [], ready := [] } from rfl, QueueSegs.init_resume io]
    obtain ⟨d0, hon⟩ := onFN_start hst
    exact ⟨rfl, rfl, thr_lt, (4, d0, 0), .inr (rkLt_left _ _ (by omega)),
      RunR.a (fun w => QueueSegs.rootStart w.rt w.g io) ⟨.execR, _⟩ d0 hon⟩
  | a V u d hon htr =>
    refine ⟨0, by simp, 0, _, rfl, rfl, ?_⟩
    have hrd := (htr.2 u).1
    have e1 : ({ ({ (V u).1.heap with ready := [.fiber 0] } : Heap) with ready := ([Task.fiber 0]).eraseIdx 0 } : Heap) =
        { (V u).1.heap with ready := [] } := rfl
    rw [e1, trA_resume {} cmm (envOfG qG) htr.1 u [] (pauseEntry (V u))]
    have hheap : (V ⟨.autoCedeR, pauseEntry (V u)⟩).1.heap = (V u).1.heap :=
      (congrArg (fun s : LS => s.1.heap) (htr.1.1 u ⟨.autoCedeR, pauseEntry (V u)⟩)).trans rfl
    have e2 : ({ (V ⟨.autoCedeR, pauseEntry (V u)⟩).1 with heap := { (V u).1.heap with ready := [] } } : Exec CM) =
        (V ⟨.autoCedeR, pauseEntry (V u)⟩).1 := by
      rw [← hrd, heap_ready_eta (V u).1.heap, ← hheap]
    rw [e2]
    refine ⟨rfl, ?_, thr_lt, _, .inl rfl, RunR.a V _ d hon⟩
    rw [hheap]; exact (htr.2 u).2
  | rb k w0 c h hh hl hn hp =>
    obtain ⟨i, hi, hget⟩ := mem_getElem (hl.2.2.1 rfl)
    refine ⟨i, hi, 0, _, hget, rfl, ?_⟩
    have hh' : HOK { h with ready := h.ready.eraseIdx i } := hh
    rcases rlb_erase hl i hi with ⟨-, -, hl'⟩ | ⟨e, -, -⟩
    · rw [trR_resume {} cmm (envOfG qG) (rS_trR qHI o k) w0]
      refine ⟨rfl, (by show (rS qHI o k _).1.heap.broken = none; rw [trR_heap (rS_trR qHI o k)]; exact hh.1), thr_lt, _,
        .inl rfl, RunR.rb k ⟨.autoCedeR, _, c, _⟩ hh' hl' ?_ (protoL_keep hp (rootKeep_refl _ _ rfl))⟩
      obtain ⟨cbs, e, ho, hr⟩ := hn
      exact ⟨cbs, e, ho, hr⟩
    · rw [hget] at e; cases e
  | cw g c h n d hh hl hc hb =>
    obtain ⟨i, hi, hget⟩ := mem_getElem (hl.2.2.2 rfl)
    refine ⟨i, hi, 1, c, hget, rfl, ?_⟩
    have hh' : HOK { h with ready := h.ready.eraseIdx i } := hh
    rcases rlb_erase hl i hi with ⟨e, -, -⟩ | ⟨-, -, hl'⟩
    · rw [hget] at e; cases e
    · cases hc with
      | new cbs _ ho hr =>
        rw [childNew_resume_L o _ cbs { h with ready := h.ready.eraseIdx i } _ (I.sv []) hr]
        refine ⟨rfl, hh.1, thr_lt, (2, 5 * s₀.length, 0), .inr (rkLt_right _ _ (by omega)),
          RunR.cb _ ⟨.execR, cbs, _, _⟩ g _ _ _ (cpr_init hok0 cbs _ _ ho) rfl hh' hl' ?_⟩
        exact rb_child hb (rootKeep_refl _ _ rfl)
      | paused U w cbs _ n d hp hown hrc =>
        have htr := cpr_trC hp
        have hown' : ownC (U w).1.heap { h with ready := h.ready.eraseIdx i } = { h with ready := h.ready.eraseIdx i } :=
          ownC_keep hown ⟨rfl, rfl, rfl⟩
        rw [trC_resume {} cmm (envOfG qG) htr w cbs _ _ hown']
        have hheap := trC_heap_at htr w .autoCedeR cbs [g, { pauseEntry (U w) with callbacks := cbs }] _ hown'
        have hrc' : RootChg w.H { h with ready := h.ready.eraseIdx i } :=
          fun j hj => hrc j (by rw [trC_conts htr w]; exact hj)
        refine ⟨rfl, by rw [hheap]; exact hh.1, thr_lt, _, .inl rfl,
          RunR.cb U _ g _ n d (cpr_frame hp _ _ _ _ hrc') rfl (by rw [hheap]; exact hh') (by rw [hheap]; exact hl') ?_⟩
        rw [hheap]
        exact rb_child hb (rootKeep_refl _ _ rfl)
      | ceded s cbs _ m hcd ho hown hrc =>
        obtain ⟨U', w', hres, hp', hheap, hfib, hcb⟩ :=
          hcd.2 cbs [g, { s.1.fib with resumeTag := .cedeR, callbacks := cbs }] { h with ready := h.ready.eraseIdx i }
            (ownC_keep hown ⟨rfl, rfl, rfl⟩) (fun j hj => hrc j hj)
        change RR _ (resume {} cmm qHI.env (cedeEntry s cbs _ _))
        rw [hres]
        have htr' := cpr_trC hp'
        have hfs' : w'.fs = [g, { s.1.fib with resumeTag := .cedeR, callbacks := cbs }] := by
          rw [← trC_fibers htr' w', hfib]
        have hcbs' : w'.cbs = cbs := by rw [← trC_cbs htr' w', hcb]
        refine ⟨rfl, by rw [hheap]; exact hh.1, thr_lt, _, .inr (rkLt_right _ _ (by omega)),
          RunR.cb U' w' g _ _ 0 hp' hfs' (by rw [hheap]; exact hh') (by rw [hheap]; exact hl') ?_⟩
        rw [hheap, hcbs']
        exact rb_child hb (rootKeep_refl _ _ rfl)
  | blk g c h hh hl =>
    exact absurd (rlb_ff hl) hne
  | woken rt ci hd h q hh hl hf =>
    obtain ⟨i, hi, hget⟩ := mem_getElem (hl.2.2.1 rfl)
    refine ⟨i, hi, 0, _, hget, rfl, ?_⟩
    have hh' : HOK2 { h with ready := h.ready.eraseIdx i } := hh
    rcases rlb_erase hl i hi with ⟨-, -, hl'⟩ | ⟨-, hb, -⟩
    · have hrd : h.ready.eraseIdx i = [] := rlb_ff hl'
      rw [rootWokenG_resume o rt ci hd _ _ _]
      obtain ⟨d', hon⟩ := onFN_start (dseg_chain I (DSeg.jnc (q := q)))
      exact ⟨rfl, hh.1, thr_lt, (0, q.length + 3, d'), .inr (rkLt_left _ _ (by omega)),
        RunR.p (jnD o childDone) ⟨.asyncContinueSuccessfulR, _, hJoined _ (Val.ocSucceeded .unit)⟩ _ d'
          ⟨q, _, _, _, _, DSeg.jnc (q := q), hon, trivial, ⟨_, rfl, hf.1, hf.2.1, hf.2.2⟩⟩ hh' hrd⟩
    · cases hb
  | pp V φ h n d hh hl hV htr he =>
    obtain ⟨i, hi, hget⟩ := mem_getElem (hl.2.2.1 rfl)
    refine ⟨i, hi, 0, _, hget, rfl, ?_⟩
    rcases rlb_erase hl i hi with ⟨-, -, hl'⟩ | ⟨-, hb, -⟩
    · have hrd : h.ready.eraseIdx i = [] := rlb_ff hl'
      have e2 : ({ h with ready := h.ready.eraseIdx i } : Heap) =
          { (V φ).1.heap with ready := h.ready.eraseIdx i } := by
        conv => lhs; rw [he]
      rw [e2, trD_resume (envOfG qG) htr φ]
      obtain ⟨a1, a2, a3, -, -, -⟩ := trD_fields htr φ
      have hb : φ.H.broken = none := by
        have := hh.1; rw [he] at this; rw [← a2]; exact this
      have ht : φ.H.timers = [] := by
        have := hh.2; rw [he] at this; rw [← a3]; exact this
      obtain ⟨q, P, S, T, J, hs, hon, hP, hJ⟩ := hV
      obtain ⟨hP', hJ'⟩ := dseg_frame I hs φ .autoCedeR (pauseEntry (V φ)) (h.ready.eraseIdx i) hP hJ
      have hbr := (trD_fields htr ⟨.autoCedeR, pauseEntry (V φ), { φ.H with ready := h.ready.eraseIdx i }⟩).2.1
      exact ⟨rfl, by rw [hbr]; exact hb, thr_lt, _, .inl rfl,
        RunR.p V _ n d ⟨q, P, S, T, J, hs, hon, hP', hJ'⟩ ⟨hb, ht⟩ hrd⟩
    · cases hb
  | done h hh hl =>
    simp [QueueSegs.rootDone] at hout

end

/-! ## The progress theorem -/

section
variable {o : Nat} {r : Rule} {s₀ : List Op} (I : ChildI qHI o (specRun r [] s₀) (s₀.map Op.toVal)) (io : IO)

/-- The ranked obligations for a kind with a dispatcher. -/
def theProg (hcp : ∀ U w, CP o r s₀ I.sv I.Ok U w → I.CP U w) (hdp : Disp o r I.sv I.Ok) (hok0 : I.Ok [])
    (hst : FA0 (fun w => QueueSegs.rootStart w.rt w.g io) (fun w => jStartL o w.rt w.g (s₀.map Op.toVal) (I.sv []))) :
    Prog (theSpec I io hst) where
  runR := RunR I io
  idleR := IdleR I io
  run_of := fun _ _ _ h => run_ofR hcp h
  idle_of := fun _ _ _ h => idle_ofR hcp h
  init := ⟨_, IdleR.init⟩
  step := fun _ _ _ h c a => stepR hcp hdp h c a
  resume := fun _ _ _ hid hout hne => resumeR hok0 hst hid hout hne

theorem qq_isResult {ob : Obs} (h : QQ (specRun r [] s₀) ob) : ob.summary.isResult = true := by
  rw [h.2]; split <;> rfl

/-- **Progress.** For a kind with a dispatcher and a root start chain, the harness has a run
that halts, and its observation meets the sequential specification. -/
theorem exists_run_of_child (hcp : ∀ U w, CP o r s₀ I.sv I.Ok U w → I.CP U w) (hdp : Disp o r I.sv I.Ok)
    (hok0 : I.Ok [])
    (hst : FA0 (fun w => QueueSegs.rootStart w.rt w.g io) (fun w => jStartL o w.rt w.g (s₀.map Op.toVal) (I.sv []))) :
    ∃ ob, outcomesP {} cmm (envOfG qG) io ob ∧ QQ (specRun r [] s₀) ob :=
  exists_obs_of_prog (theProg I io hcp hdp hok0 hst) (fun _ h => qq_isResult h)

end

end CatsEffectInLean.Proofs.Phase8.QueueProg
