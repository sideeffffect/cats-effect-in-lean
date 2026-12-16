import CatsEffectInLean.Proofs.Phase8.QueueConcCore
import CatsEffectInLean.Proofs.Phase8.QueueHI

/-!
# The child interface from op chains (track Q6, batch 8.11)

`QueueConcCore.ChildI` from three kinds of op chains, generic in the queue kind:

* an op that does not block (`NBD`): one chain from the script boundary to the next boundary;
  the spec gives the events and the new contents;
* an op that blocks (`BlkD`): three chains, cut at the cont cell (`ioCont`) and at the handle
  (`deferredReg`), to a suspended state at `EndFiber`; the spec blocks;
* `cede`: one chain to `IO.cede`, then `run()` after the cede.

The kind gives a dispatcher (`Disp`): for each contents and op, which chain applies. The child's
positions are the families on these chains (`CSeg`); `cnorm` classifies each position by rank
recursion over the segments.
-/

namespace CatsEffectInLean.Proofs.Phase8.QueueConcChild

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Proofs.Phase8.SeqEnv CatsEffectInLean.Proofs.Phase8.QueueChild
open CatsEffectInLean.Proofs.Phase8.FamChain CatsEffectInLean.Proofs.Phase8.FamFrame
open CatsEffectInLean.Proofs.Phase8.QueueFam CatsEffectInLean.Proofs.Phase8.QueueFam2
open CatsEffectInLean.Proofs.Phase8.QueueFam3 CatsEffectInLean.Proofs.Phase8.QueueSpecSteps
open CatsEffectInLean.Proofs.Phase8.QueueConcCore CatsEffectInLean.Proofs.Phase8.QueueFamL
open CatsEffectInLean.Proofs.Phase8.MultiFiber (MStep MCStep)
open CatsEffectInLean.Proofs.Phase8.QueueHI (qHI)

set_option autoImplicit false
set_option maxRecDepth 20000

section
variable (o : Nat) (r : Rule) (sv : List Val → List Val) (Ok : List Val → Prop)

/-- An op that does not block, at contents `q`. -/
structure NBD (q : List Val) (op : Op) (rest : List Op) where
  q' : List Val
  f : Heap → Heap
  es : List (Nat × Nat × Val)
  ch : FC (fun _ => True) (cBL o (sv q) ((op :: rest).map Op.toVal))
    (fun φ => cBL o (sv q') (rest.map Op.toVal) (reH φ (f φ.H)))
  spec : specOp r q op = some (es, q')
  ev : ∀ H, evs (f H).out = evs H.out ++ es
  sh : ∀ H, (f H).conts = H.conts ∧ (f H).ready = H.ready ∧ (f H).broken = H.broken ∧
    (f H).timers = H.timers ∧ (f H).handles = H.handles
  ok : Ok q'

/-- The suspended state `X` of an op that blocks, started at frame `w`: the root's view is
the frame's. -/
def BlkW (X : LS) (w : CFr CM) : Prop :=
  X.2 = .endFiber ∧ X.1.fib.outcome = none ∧ X.1.fib.id = 1 ∧ X.1.fibers = w.fs ∧ X.1.fib.callbacks = w.cbs ∧
    X.1.heap.ready = w.H.ready ∧ X.1.heap.broken = w.H.broken ∧ X.1.heap.timers = w.H.timers ∧
    w.H.handles ≤ X.1.heap.handles ∧ RootKeep w.H X.1.heap

/-- An op that blocks, at contents `q`: three chains to a suspended state. -/
structure BlkD (q : List Val) (op : Op) (rest : List Op) where
  B : Nat → CFr CM → LS
  C : Nat → Nat → CFr CM → LS
  D : Nat → Nat → CFr CM → LS
  hA : FC (fun _ => True) (cBL o (sv q) ((op :: rest).map Op.toVal))
    (fun w => B w.H.conts.length (reH w { w.H with conts := w.H.conts ++ [cellC] }))
  hB : ∀ c, FC (HasCell c) (B c) (fun w => C c w.H.handles (reH w { w.H with handles := w.H.handles + 1 }))
  hC : ∀ c hd, FC (HasCell c) (C c hd) (D c hd)
  tB : ∀ c, TrC (B c)
  tC : ∀ c hd, TrC (C c hd)
  dF : ∀ c hd w, HasCell c w → BlkW (D c hd w) w
  dOut : ∀ c hd w, evs (D c hd w).1.heap.out = evs w.H.out ++ blockEvs op
  spec : specOp r q op = none

/-- An op that blocks with one allocation (track Q7): the cont cell of `IOCont`, then a chain to
a suspended state at `EndFiber`. The `Async` queues block this way (`F.cont`/`F.async`, no
`Deferred` and no handle). -/
structure Blk1D (q : List Val) (op : Op) (rest : List Op) where
  B : Nat → CFr CM → LS
  D : Nat → CFr CM → LS
  hA : FC (fun _ => True) (cBL o (sv q) ((op :: rest).map Op.toVal))
    (fun w => B w.H.conts.length (reH w { w.H with conts := w.H.conts ++ [cellC] }))
  hB : ∀ c, FC (HasCell c) (B c) (D c)
  tB : ∀ c, TrC (B c)
  dF : ∀ c w, HasCell c w → BlkW (D c w) w
  dOut : ∀ c w, evs (D c w).1.heap.out = evs w.H.out ++ blockEvs op
  spec : specOp r q op = none

/-- The dispatcher of a kind. -/
def Disp : Prop :=
  ∀ q op rest, Ok q → op ≠ .cede →
    Nonempty (NBD o r sv Ok q op rest) ∨ Nonempty (BlkD o r sv q op rest) ∨ Nonempty (Blk1D o r sv q op rest)

end

section
variable {o : Nat} {r : Rule} {s₀ : List Op} {sv : List Val → List Val} {Ok : List Val → Prop}

/-- The child's segments: precondition, start, end, bookkeeping, rank. -/
inductive CSeg (o : Nat) (r : Rule) (s₀ : List Op) (sv : List Val → List Val) (Ok : List Val → Prop) :
    (CFr CM → Prop) → (CFr CM → LS) → (CFr CM → LS) → (CFr CM → Prop) → Nat → Prop
  | bnd (q : List Val) (rest : List Op) :
      CSeg o r s₀ sv Ok (fun _ => True) (cBL o (sv q) (rest.map Op.toVal)) (cBL o (sv q) (rest.map Op.toVal))
        (fun w => BK r s₀ w.H.out q rest ∧ Ok q) (5 * rest.length)
  | nb (q : List Val) (op : Op) (rest : List Op) (d : NBD o r sv Ok q op rest) :
      CSeg o r s₀ sv Ok (fun _ => True) (cBL o (sv q) ((op :: rest).map Op.toVal))
        (fun φ => cBL o (sv d.q') (rest.map Op.toVal) (reH φ (d.f φ.H)))
        (fun w => BK r s₀ w.H.out q (op :: rest)) (5 * rest.length + 4)
  | bA (q : List Val) (op : Op) (rest : List Op) (d : BlkD o r sv q op rest) :
      CSeg o r s₀ sv Ok (fun _ => True) (cBL o (sv q) ((op :: rest).map Op.toVal))
        (fun w => d.B w.H.conts.length (reH w { w.H with conts := w.H.conts ++ [cellC] }))
        (fun w => BK r s₀ w.H.out q (op :: rest)) (5 * rest.length + 4)
  | bB (q : List Val) (op : Op) (rest : List Op) (d : BlkD o r sv q op rest) (c : Nat) :
      CSeg o r s₀ sv Ok (HasCell c) (d.B c) (fun w => d.C c w.H.handles (reH w { w.H with handles := w.H.handles + 1 }))
        (fun w => BK r s₀ w.H.out q (op :: rest)) (5 * rest.length + 3)
  | bC (q : List Val) (op : Op) (rest : List Op) (d : BlkD o r sv q op rest) (c hd : Nat) :
      CSeg o r s₀ sv Ok (HasCell c) (d.C c hd) (d.D c hd) (fun w => BK r s₀ w.H.out q (op :: rest)) (5 * rest.length + 2)
  | b1A (q : List Val) (op : Op) (rest : List Op) (d : Blk1D o r sv q op rest) :
      CSeg o r s₀ sv Ok (fun _ => True) (cBL o (sv q) ((op :: rest).map Op.toVal))
        (fun w => d.B w.H.conts.length (reH w { w.H with conts := w.H.conts ++ [cellC] }))
        (fun w => BK r s₀ w.H.out q (op :: rest)) (5 * rest.length + 4)
  | b1B (q : List Val) (op : Op) (rest : List Op) (d : Blk1D o r sv q op rest) (c : Nat) :
      CSeg o r s₀ sv Ok (HasCell c) (d.B c) (d.D c) (fun w => BK r s₀ w.H.out q (op :: rest)) (5 * rest.length + 3)
  | cS (q : List Val) (rest : List Op) :
      CSeg o r s₀ sv Ok (fun _ => True) (cBL o (sv q) ((Op.cede :: rest).map Op.toVal))
        (cedeL o (sv q) (rest.map Op.toVal)) (fun w => BK r s₀ w.H.out q (.cede :: rest) ∧ Ok q)
        (5 * rest.length + 4)
  | cT (q : List Val) (rest : List Op) :
      CSeg o r s₀ sv Ok (fun _ => True) (cedeL o (sv q) (rest.map Op.toVal)) (cedeL o (sv q) (rest.map Op.toVal))
        (fun w => BK r s₀ w.H.out q (.cede :: rest) ∧ Ok q) (5 * rest.length + 3)

theorem rootKeep_set {H H' : Heap} {c : Nat} {x : ContState} (hc : H.conts[c]? = some cellC)
    (e : H'.conts = H.conts.set c x) : RootKeep H H' := by
  intro i v hv h0
  rw [e, List.getElem?_set]
  by_cases ei : c = i
  · subst ei; rw [hc] at hv; cases hv; simp [cellC] at h0
  · simp [ei, hv]

/-- A child position: a family on a segment, with precondition and bookkeeping, transparent. -/
def CP (o : Nat) (r : Rule) (s₀ : List Op) (sv : List Val → List Val) (Ok : List Val → Prop)
    (U : CFr CM → LS) (w : CFr CM) : Prop :=
  ∃ P S T J n, CSeg o r s₀ sv Ok P S T J n ∧ OnF {} cmm qHI.env TrC P S U T ∧ P w ∧ J w ∧ TrC U

theorem cseg_chain {P : CFr CM → Prop} {S T : CFr CM → LS} {J : CFr CM → Prop} {n : Nat}
    (h : CSeg o r s₀ sv Ok P S T J n) : FC P S T := by
  cases h with
  | bnd => exact .refl _
  | nb q op rest d => exact d.ch
  | bA q op rest d => exact d.hA
  | bB q op rest d c => exact d.hB c
  | bC q op rest d c hd => exact d.hC c hd
  | b1A q op rest d => exact d.hA
  | b1B q op rest d c => exact d.hB c
  | cS q rest => exact cedeL_F o (sv q) (rest.map Op.toVal)
  | cT => exact .refl _

theorem cedeF_trC (sv' : List Val) (rest : List Val) : TrC (cedeL o sv' rest) := cedeL_trC o sv' rest

theorem cseg_trS {P : CFr CM → Prop} {S T : CFr CM → LS} {J : CFr CM → Prop} {n : Nat}
    (h : CSeg o r s₀ sv Ok P S T J n) : TrC S := by
  cases h with
  | bnd | nb | bA | b1A | cS => exact cBL_trC _ _ _
  | b1B q op rest d c => exact d.tB c
  | bB q op rest d c => exact d.tB c
  | bC q op rest d c hd => exact d.tC c hd
  | cT => exact cedeF_trC _ _

/-- Precondition and bookkeeping read only the child's cells and owned fields. -/
theorem cseg_frame {P : CFr CM → Prop} {S T : CFr CM → LS} {J : CFr CM → Prop} {n : Nat}
    (h : CSeg o r s₀ sv Ok P S T J n) (w : CFr CM) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb))
    (fs : List (Fiber CM)) (H : Heap) (hr : RootChg w.H H) (hP : P w) (hJ : J w) :
    P ⟨rt, cbs, fs, ownC w.H H⟩ ∧ J ⟨rt, cbs, fs, ownC w.H H⟩ := by
  cases h with
  | bnd | nb | bA | cS | cT => exact ⟨trivial, hJ⟩
  | bB q op rest d c => exact ⟨hr c hP, hJ⟩
  | bC q op rest d c hd => exact ⟨hr c hP, hJ⟩
  | b1A => exact ⟨trivial, hJ⟩
  | b1B q op rest d c => exact ⟨hr c hP, hJ⟩

/-- The frame relation of a cut: the root's view is kept. -/
def FrRel (w w' : CFr CM) : Prop :=
  w'.cbs = w.cbs ∧ w'.fs = w.fs ∧ w'.H.ready = w.H.ready ∧ w'.H.broken = w.H.broken ∧ w'.H.timers = w.H.timers ∧
    w.H.handles ≤ w'.H.handles ∧ RootKeep w.H w'.H

theorem FrRel.refl (w : CFr CM) : FrRel w w :=
  ⟨rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rootKeep_refl _ _ rfl⟩

theorem schg_of {U U' : CFr CM → LS} (hU : TrC U) (hU' : TrC U') {w w' : CFr CM} (hf : FrRel w w') :
    SChg (U w) (U' w') := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hf
  have e1 := trC_heap hU w
  have e2 := trC_heap hU' w'
  refine ⟨by rw [trC_fibers hU' w', trC_fibers hU w, h2], by rw [trC_cbs hU' w', trC_cbs hU w, h1], ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, e2]; exact h3
  · rw [e1, e2]; exact h4
  · rw [e1, e2]; exact h5
  · rw [e1, e2]; exact h6
  · rw [e1, e2]; exact h7

/-- A terminal position: a block, a `cede`, or the end of the script. -/
def Term (o : Nat) (r : Rule) (s₀ : List Op) (sv : List Val → List Val) (Ok : List Val → Prop) (s : LS) : Prop :=
  CedeOK qHI (CP o r s₀ sv Ok) s ∨
  (s.2 = .endFiber ∧ evs s.1.heap.out = (specRun r [] s₀).1 ∧ (specRun r [] s₀).2 = true) ∨
  (∃ q w, s = cBL o (sv q) [] w ∧ BK r s₀ s.1.heap.out q [] ∧ Ok q)

/-- The `cede` terminal: `run()` after the cede at any later world is the next boundary. -/
theorem cedeT_ok (q : List Val) (rest : List Op) (w : CFr CM) (hb : BK r s₀ w.H.out q (.cede :: rest)) (hok : Ok q) :
    CedeOK qHI (CP o r s₀ sv Ok) (cedeL o (sv q) (rest.map Op.toVal) w) := by
  refine ⟨QueueSegs.cede_mcstep o w.rt w.cbs w.fs _ _, ?_⟩
  intro cbs fs h hown _
  have hr : h.refs = sv q := ((ownC_self_iff _ _).mp hown).1
  have ho : h.out = w.H.out := ((ownC_self_iff _ _).mp hown).2.1
  refine ⟨cBL o (sv q) (rest.map Op.toVal), ⟨.cedeR, cbs, fs, h⟩, ?_, ?_, ?_, rfl, rfl⟩
  · have := QueueSegs.cede_resume o w.rt cbs w.fs fs { w.H with refs := sv q } h (rest.map Op.toVal)
    have eh : ({ h with refs := sv q } : Heap) = h := by rw [← hr]
    refine this.trans ?_
    show _ = StepResult.continue ⟨(QueueSegs.cBH o .cedeR cbs fs { h with refs := sv q } (rest.map Op.toVal)).1,
      (QueueSegs.cBH o .cedeR cbs fs { h with refs := sv q } (rest.map Op.toVal)).2, 512, 1024, false⟩
    rw [eh]
  · refine ⟨_, _, _, _, _, .bnd q rest, onF_start (.refl _), trivial, ⟨?_, hok⟩, cBL_trC _ _ _⟩
    have hs : specOp r q .cede = some ([], q) := rfl
    exact bk_step hb hs (by simp [ho])
  · show ({ h with refs := sv q } : Heap) = h
    rw [← hr]

theorem rootKeep_append (H : Heap) (v : ContState) : RootKeep H { H with conts := H.conts ++ [v] } :=
  fun i _ h _ => getElem?_append_old _ _ i _ h

/-- The end of a segment: the start of a segment of smaller rank (same state), or a terminal
position. -/
theorem cseg_end (hd : Disp o r sv Ok) {P : CFr CM → Prop} {S T : CFr CM → LS} {J : CFr CM → Prop} {n : Nat}
    (h : CSeg o r s₀ sv Ok P S T J n) (w : CFr CM) (hP : P w) (hJ : J w) :
    (∃ P' S' T' J' n' w', CSeg o r s₀ sv Ok P' S' T' J' n' ∧ n' < n ∧ T w = S' w' ∧ P' w' ∧ J' w' ∧ FrRel w w') ∨
    (TrC T ∧ Term o r s₀ sv Ok (T w)) ∨
    (BlkW (T w) w ∧ evs (T w).1.heap.out = (specRun r [] s₀).1 ∧ (specRun r [] s₀).2 = true) := by
  cases h with
  | bnd q rest =>
    obtain ⟨hb, hok⟩ := hJ
    cases rest with
    | nil => exact .inr (.inl ⟨cBL_trC _ _ _, .inr (.inr ⟨q, w, rfl, hb, hok⟩)⟩)
    | cons op rest' =>
      by_cases hc : op = .cede
      · subst hc
        exact .inl ⟨_, _, _, _, _, w, .cS q rest', by simp; omega, rfl, trivial, ⟨hb, hok⟩, FrRel.refl w⟩
      · rcases hd q op rest' hok hc with hn | hn
        · obtain ⟨d⟩ := hn
          exact .inl ⟨_, _, _, _, _, w, .nb q op rest' d, by simp; omega, rfl, trivial, hb, FrRel.refl w⟩
        · rcases hn with hn | hn
          · obtain ⟨d⟩ := hn
            exact .inl ⟨_, _, _, _, _, w, .bA q op rest' d, by simp; omega, rfl, trivial, hb, FrRel.refl w⟩
          · obtain ⟨d⟩ := hn
            exact .inl ⟨_, _, _, _, _, w, .b1A q op rest' d, by simp; omega, rfl, trivial, hb, FrRel.refl w⟩
  | nb q op rest d =>
    obtain ⟨s1, s2, s3, s4, s5⟩ := d.sh w.H
    refine .inl ⟨_, _, _, _, _, reH w (d.f w.H), .bnd d.q' rest, by omega, rfl, trivial,
      ⟨bk_step hJ d.spec (d.ev w.H), d.ok⟩, rfl, rfl, s2, s3, s4, by simp [reH, s5], rootKeep_refl _ _ s1⟩
  | bA q op rest d =>
    exact .inl ⟨_, _, _, _, _, _, .bB q op rest d w.H.conts.length, by omega, rfl, getElem?_append_cell _ _, hJ,
      rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rootKeep_append _ _⟩
  | bB q op rest d c =>
    exact .inl ⟨_, _, _, _, _, _, .bC q op rest d c w.H.handles, by omega, rfl, hP, hJ,
      rfl, rfl, rfl, rfl, rfl, Nat.le_succ _, rootKeep_refl _ _ rfl⟩
  | bC q op rest d c hd' =>
    exact .inr (.inr ⟨d.dF c hd' w hP, bk_block hJ d.spec (d.dOut c hd' w)⟩)
  | b1A q op rest d =>
    exact .inl ⟨_, _, _, _, _, _, .b1B q op rest d w.H.conts.length, by omega, rfl, getElem?_append_cell _ _, hJ,
      rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rootKeep_append _ _⟩
  | b1B q op rest d c =>
    exact .inr (.inr ⟨d.dF c w hP, bk_block hJ d.spec (d.dOut c w)⟩)
  | cS q rest => exact .inl ⟨_, _, _, _, _, w, .cT q rest, by omega, rfl, trivial, hJ, FrRel.refl w⟩
  | cT q rest => exact .inr (.inl ⟨cedeF_trC _ _, .inl (cedeT_ok q rest w hJ.1 hJ.2)⟩)

/-- Every child position is classified. -/
theorem cnorm (hd : Disp o r sv Ok) (U : CFr CM → LS) (w : CFr CM) (hU : CP o r s₀ sv Ok U w) :
    CNorm qHI o (specRun r [] s₀) sv Ok (CP o r s₀ sv Ok) (U w) := by
  obtain ⟨P, S, T, J, n, hs, hon, hP, hJ, htU⟩ := hU
  induction n using Nat.strongRecOn generalizing P S T J U w with
  | _ n ih =>
    rcases onF_next hon with rfl | ⟨_, U', hst, hon'⟩
    · rcases cseg_end hd hs w hP hJ with ⟨P', S', T', J', n', w', hs', hlt, e, hP', hJ', -⟩ | ⟨-, hterm⟩ |
          ⟨hbw, hev, hfl⟩
      · rw [e]
        exact ih n' hlt S' w' P' S' T' J' hs' (onF_start (cseg_chain hs')) hP' hJ' (cseg_trS hs')
      · rcases hterm with h | h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr h)))
      · exact .inr (.inr (.inr (.inl ⟨hbw.1, hev, hfl⟩)))
    · have hms := hst w hP
      rcases onF_next hon' with rfl | ⟨htr', -⟩
      · rcases cseg_end hd hs w hP hJ with ⟨P', S', T', J', n', w', hs', -, e, hP', hJ', hfr⟩ | ⟨htT, -⟩ |
            ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩, hev, hfl⟩
        · refine .inl ⟨S', w', e ▸ hms, ⟨_, _, _, _, _, hs', onF_start (cseg_chain hs'), hP', hJ', cseg_trS hs'⟩,
            schg_of htU (cseg_trS hs') hfr⟩
        · exact .inl ⟨U', w, hms, ⟨_, _, _, _, _, hs, hon', hP, hJ, htT⟩, schg_of htU htT (FrRel.refl w)⟩
        · have eh := trC_heap htU w
          refine .inr (.inr (.inl ⟨U' w, hms, b1, b2, b3, by rw [b4, trC_fibers htU w], by rw [b5, trC_cbs htU w],
            ?_, ?_, ?_, ?_, ?_, hev, hfl⟩))
          · rw [b6, eh]; rfl
          · rw [b7, eh]; rfl
          · rw [b8, eh]; rfl
          · rw [eh]; exact b9
          · rw [eh]; exact b10
      · exact .inl ⟨U', w, hms, ⟨_, _, _, _, _, hs, hon', hP, hJ, htr'⟩, schg_of htU htr' (FrRel.refl w)⟩

/-- The child interface from a dispatcher and the drain chains. -/
def mkChildI (hd : Disp o r sv Ok) (hok0 : Ok [])
    (drStep : ∀ a q (c : Fiber CM), Ok (a :: q) → Ok q ∧
      FD c (fun _ => True) (drL o (sv (a :: q)) c)
        (fun φ => drL o (sv q) c (reD φ { φ.H with out := ev evDrained 0 a :: φ.H.out })))
    (drEnd : ∀ (c : Fiber CM), Ok [] →
      FD c (fun _ => True) (drL o (sv []) c)
        (fun φ => rootEnd { φ.H with refs := sv [], trace := .outcomeCb .root (.succeeded .unit) :: φ.H.trace }
          [φ.g, c])) : ChildI qHI o (specRun r [] s₀) (s₀.map Op.toVal) where
  sv := sv
  Ok := Ok
  CP := CP o r s₀ sv Ok
  trc := fun _ _ h => by obtain ⟨_, _, _, _, _, _, _, _, _, ht⟩ := h; exact ht
  frame := fun _ w rt cbs fs H h hr => by
    obtain ⟨P, S, T, J, n, hs, hon, hP, hJ, htU⟩ := h
    obtain ⟨hP', hJ'⟩ := cseg_frame hs w rt cbs fs H hr hP hJ
    exact ⟨P, S, T, J, n, hs, hon, hP', hJ', htU⟩
  cls := cnorm hd
  init := fun cbs fs H ho =>
    ⟨_, _, _, _, _, .bnd [] s₀, onF_start (.refl _), trivial, ⟨by simp only; rw [ho]; exact bk_init r s₀, hok0⟩,
      cBL_trC _ _ _⟩
  drStep := drStep
  drEnd := drEnd

end

end CatsEffectInLean.Proofs.Phase8.QueueConcChild
