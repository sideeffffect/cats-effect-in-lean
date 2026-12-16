import CatsEffectInLean.Proofs.Phase8.QueueConcChild

/-!
# Ranked positions of the Queue harness (Phase 8 batch 8.13, track Q8)

The progress lemma (`MultiFiberProg.exists_obs_of_prog`) needs a rank that goes down at each
step of the chosen schedule. This module gives ranks to the positions of the coupling proof of
track Q6 (`QueueConcCore`, `QueueConcChild`):

* `FCN`, `OnFN`: a family chain with its length, and a family on a chain with the number of
  steps to the chain's end;
* `CPR n d`: a child position on a segment of rank `n` (`CSeg`), `d` steps before the segment's
  end. `cnormR` classifies it as `cnorm` does, and a step to a position lowers `(n, d)`
  lexicographically; a `cede` resumes at a position of smaller segment rank (`CedeOKR`);
* `PPosR n d`: the same for the root after the join (`DSeg`); `pnormR`.

The proofs follow `cseg_end`, `cnorm` and `pnorm` of track Q6 with the ranks added.
-/

namespace CatsEffectInLean.Proofs.Phase8.QueueProgPos

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Proofs.Phase8.SeqEnv CatsEffectInLean.Proofs.Phase8.QueueChild
open CatsEffectInLean.Proofs.Phase8.FamChain CatsEffectInLean.Proofs.Phase8.FamFrame
open CatsEffectInLean.Proofs.Phase8.QueueFam CatsEffectInLean.Proofs.Phase8.QueueFam2
open CatsEffectInLean.Proofs.Phase8.QueueFam3 CatsEffectInLean.Proofs.Phase8.QueueSpecSteps
open CatsEffectInLean.Proofs.Phase8.QueueConcCore CatsEffectInLean.Proofs.Phase8.QueueFamL
open CatsEffectInLean.Proofs.Phase8.QueueConcChild
open CatsEffectInLean.Proofs.Phase8.QueueHI (qHI)
open CatsEffectInLean.Proofs.Phase8.MultiFiber (MStep MCStep)
open CatsEffectInLean.Proofs.Phase8.QueueSegs (childDone)

set_option autoImplicit false
set_option maxRecDepth 20000

/-! ## Chains with a length -/

section
variable {W : Type} (Tr : (W → LS) → Prop) (P : W → Prop)

/-- A family chain of exactly `n` steps. -/
inductive FCN : (W → LS) → (W → LS) → Nat → Prop
  | refl (F : W → LS) : FCN F F 0
  | step (F F' G : W → LS) (n : Nat) : Tr F → (∀ w, P w → MS (F w) (F' w)) → FCN F' G n → FCN F G (n + 1)

/-- `U` is on the chain from `S` to `T`, `n` steps before `T`. -/
inductive OnFN : (W → LS) → (W → LS) → (W → LS) → Nat → Prop
  | here (S T : W → LS) (n : Nat) : FCN Tr P S T n → OnFN S S T n
  | later (S S' U T : W → LS) (n : Nat) : Tr S → (∀ w, P w → MS (S w) (S' w)) → OnFN S' U T n → OnFN S U T n

variable {Tr P}

theorem fcn_of_fchain {S T : W → LS} (h : FChain {} cmm qHI.env Tr P S T) : ∃ n, FCN Tr P S T n := by
  induction h with
  | refl F => exact ⟨0, .refl F⟩
  | step F F' G ht hs _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨n + 1, .step F F' G n ht hs hn⟩

theorem fchain_of_fcn {S T : W → LS} {n : Nat} (h : FCN Tr P S T n) : FChain {} cmm qHI.env Tr P S T := by
  induction h with
  | refl F => exact .refl F
  | step F F' G n ht hs _ ih => exact .step F F' G ht hs ih

theorem onFN_start {S T : W → LS} (h : FChain {} cmm qHI.env Tr P S T) : ∃ n, OnFN Tr P S S T n := by
  obtain ⟨n, hn⟩ := fcn_of_fchain h
  exact ⟨n, .here S T n hn⟩

theorem onFN_onF {S U T : W → LS} {n : Nat} (h : OnFN Tr P S U T n) : OnF {} cmm qHI.env Tr P S U T := by
  induction h with
  | here S T n hc => exact .here S T (fchain_of_fcn hc)
  | later S S' U T n ht hs _ ih => exact .later S S' U T ht hs ih

theorem onFN_next {S U T : W → LS} {n : Nat} (h : OnFN Tr P S U T n) :
    (n = 0 ∧ U = T) ∨
      ∃ m, n = m + 1 ∧ Tr U ∧ ∃ U', (∀ w, P w → MS (U w) (U' w)) ∧ OnFN Tr P S U' T m := by
  induction h with
  | here S T n hc =>
    cases hc with
    | refl => exact .inl ⟨rfl, rfl⟩
    | step _ F' _ m ht hs hr => exact .inr ⟨m, rfl, ht, F', hs, .later S F' F' T m ht hs (.here F' T m hr)⟩
  | later S S' U T n ht hs _ ih =>
    rcases ih with ⟨e, rfl⟩ | ⟨m, e, htu, U', hu, hc⟩
    · exact .inl ⟨e, rfl⟩
    · exact .inr ⟨m, e, htu, U', hu, .later S S' U' T m ht hs hc⟩

end

/-- The lexicographic order of pairs (segment rank, steps to the segment's end). -/
def NdLt (n' d' n d : Nat) : Prop := n' < n ∨ (n' = n ∧ d' < d)

/-! ## Ranked child positions -/

section
variable {o : Nat} {r : Rule} {s₀ : List Op} {sv : List Val → List Val} {Ok : List Val → Prop}

variable (o r s₀ sv Ok) in
/-- A child position on a segment of rank `n`, `d` steps before the segment's end. -/
def CPR (n d : Nat) (U : CFr CM → LS) (w : CFr CM) : Prop :=
  ∃ P S T J, CSeg o r s₀ sv Ok P S T J n ∧ OnFN TrC P S U T d ∧ P w ∧ J w ∧ TrC U

theorem cp_of_cpr {n d : Nat} {U : CFr CM → LS} {w : CFr CM} (h : CPR o r s₀ sv Ok n d U w) :
    CP o r s₀ sv Ok U w := by
  obtain ⟨P, S, T, J, hs, hon, hP, hJ, htU⟩ := h
  exact ⟨P, S, T, J, n, hs, onFN_onF hon, hP, hJ, htU⟩

theorem cpr_trC {n d : Nat} {U : CFr CM → LS} {w : CFr CM} (h : CPR o r s₀ sv Ok n d U w) : TrC U := by
  obtain ⟨_, _, _, _, _, _, _, _, htU⟩ := h; exact htU

/-- The frame rule of ranked positions (as `ChildI.frame`). -/
theorem cpr_frame {n d : Nat} {U : CFr CM → LS} {w : CFr CM} (h : CPR o r s₀ sv Ok n d U w)
    (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CM)) (H : Heap) (hr : RootChg w.H H) :
    CPR o r s₀ sv Ok n d U ⟨rt, cbs, fs, ownC w.H H⟩ := by
  obtain ⟨P, S, T, J, hs, hon, hP, hJ, htU⟩ := h
  obtain ⟨hP', hJ'⟩ := cseg_frame hs w rt cbs fs H hr hP hJ
  exact ⟨P, S, T, J, hs, hon, hP', hJ', htU⟩

variable (o r s₀ sv Ok) in
/-- A `cede` whose `run()` resumes at a position of segment rank `m`, at the start of that
segment. -/
def CedeOKR (m : Nat) (s : LS) : Prop :=
  MCStep s ∧ ∀ (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CM)) (h : Heap),
    ownC s.1.heap h = h → RootChg s.1.heap h →
    ∃ U' w', resume {} cmm qHI.env (cedeEntry s cbs h fs) = .continue ⟨(U' w').1, (U' w').2, 512, 1024, false⟩ ∧
      CPR o r s₀ sv Ok m 0 U' w' ∧ (U' w').1.heap = h ∧ (U' w').1.fibers = fs ∧ (U' w').1.fib.callbacks = cbs

theorem cedeOK_of_R {m : Nat} {s : LS} (h : CedeOKR o r s₀ sv Ok m s) : CedeOK qHI (CP o r s₀ sv Ok) s := by
  refine ⟨h.1, fun cbs fs hp hown hrc => ?_⟩
  obtain ⟨U', w', e, hc, h1, h2, h3⟩ := h.2 cbs fs hp hown hrc
  exact ⟨U', w', e, cp_of_cpr hc, h1, h2, h3⟩

/-- The `cede` terminal with its rank: `run()` after the cede is the next boundary. -/
theorem cedeT_okR (q : List Val) (rest : List Op) (w : CFr CM) (hb : BK r s₀ w.H.out q (.cede :: rest))
    (hok : Ok q) : CedeOKR o r s₀ sv Ok (5 * rest.length) (cedeL o (sv q) (rest.map Op.toVal) w) := by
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
  · refine ⟨_, _, _, _, .bnd q rest, .here _ _ 0 (.refl _), trivial, ⟨?_, hok⟩, cBL_trC _ _ _⟩
    have hs : specOp r q .cede = some ([], q) := rfl
    exact bk_step hb hs (by simp [ho])
  · show ({ h with refs := sv q } : Heap) = h
    rw [← hr]

/-- The end of a segment, with ranks (as `cseg_end`). -/
theorem cseg_endR (hd : Disp o r sv Ok) {P : CFr CM → Prop} {S T : CFr CM → LS} {J : CFr CM → Prop} {n : Nat}
    (h : CSeg o r s₀ sv Ok P S T J n) (w : CFr CM) (hP : P w) (hJ : J w) :
    (∃ P' S' T' J' n' w', CSeg o r s₀ sv Ok P' S' T' J' n' ∧ n' < n ∧ T w = S' w' ∧ P' w' ∧ J' w' ∧ FrRel w w') ∨
    (TrC T ∧ ∃ m, m < n ∧ CedeOKR o r s₀ sv Ok m (T w)) ∨
    (TrC T ∧ ∃ q w1, T w = cBL o (sv q) [] w1 ∧ BK r s₀ (T w).1.heap.out q [] ∧ Ok q) ∨
    (BlkW (T w) w ∧ evs (T w).1.heap.out = (specRun r [] s₀).1 ∧ (specRun r [] s₀).2 = true) := by
  cases h with
  | bnd q rest =>
    obtain ⟨hb, hok⟩ := hJ
    cases rest with
    | nil => exact .inr (.inr (.inl ⟨cBL_trC _ _ _, q, w, rfl, hb, hok⟩))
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
    exact .inr (.inr (.inr ⟨d.dF c hd' w hP, bk_block hJ d.spec (d.dOut c hd' w)⟩))
  | b1A q op rest d =>
    exact .inl ⟨_, _, _, _, _, _, .b1B q op rest d w.H.conts.length, by omega, rfl, getElem?_append_cell _ _, hJ,
      rfl, rfl, rfl, rfl, rfl, Nat.le_refl _, rootKeep_append _ _⟩
  | b1B q op rest d c =>
    exact .inr (.inr (.inr ⟨d.dF c w hP, bk_block hJ d.spec (d.dOut c w)⟩))
  | cS q rest => exact .inl ⟨_, _, _, _, _, w, .cT q rest, by omega, rfl, trivial, hJ, FrRel.refl w⟩
  | cT q rest => exact .inr (.inl ⟨cedeF_trC _ _, _, by omega, cedeT_okR q rest w hJ.1 hJ.2⟩)

/-- Every ranked child position is classified (as `cnorm`); a step to a position lowers the
rank, a `cede` resumes at a smaller segment rank. -/
theorem cnormR (hd : Disp o r sv Ok) (U : CFr CM → LS) (w : CFr CM) (n d : Nat)
    (hU : CPR o r s₀ sv Ok n d U w) :
    (∃ U' w' n' d', MS (U w) (U' w') ∧ CPR o r s₀ sv Ok n' d' U' w' ∧ SChg (U w) (U' w') ∧ NdLt n' d' n d) ∨
    (∃ m, m < n ∧ CedeOKR o r s₀ sv Ok m (U w)) ∨
    (∃ X, MS (U w) X ∧ BlkX (specRun r [] s₀) (U w) X) ∨
    ((U w).2 = .endFiber ∧ evs (U w).1.heap.out = (specRun r [] s₀).1 ∧ (specRun r [] s₀).2 = true) ∨
    (∃ q w1, U w = cBL o (sv q) [] w1 ∧ BK r s₀ (U w).1.heap.out q [] ∧ Ok q) := by
  obtain ⟨P, S, T, J, hs, hon, hP, hJ, htU⟩ := hU
  induction n using Nat.strongRecOn generalizing P S T J U w d with
  | _ n ih =>
    rcases onFN_next hon with ⟨rfl, rfl⟩ | ⟨m, rfl, _, U', hst, hon'⟩
    · rcases cseg_endR hd hs w hP hJ with ⟨P', S', T', J', n', w', hs', hlt, e, hP', hJ', -⟩ |
          ⟨-, m, hm, hc⟩ | ⟨-, hterm⟩ | ⟨hbw, hev, hfl⟩
      · rw [e]
        obtain ⟨d', hon2⟩ := onFN_start (cseg_chain hs')
        rcases ih n' hlt S' w' d' P' S' T' J' hs' hon2 hP' hJ' (cseg_trS hs') with
          ⟨U2, w2, n2, d2, h1, h2, h3, h4⟩ | ⟨m, hm, hc⟩ | h | h | h
        · refine .inl ⟨U2, w2, n2, d2, h1, h2, h3, ?_⟩
          unfold NdLt at h4 ⊢; omega
        · exact .inr (.inl ⟨m, by omega, hc⟩)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr h)))
      · exact .inr (.inl ⟨m, hm, hc⟩)
      · exact .inr (.inr (.inr (.inr hterm)))
      · exact .inr (.inr (.inr (.inl ⟨hbw.1, hev, hfl⟩)))
    · have hms := hst w hP
      rcases onFN_next hon' with ⟨rfl, rfl⟩ | ⟨m', rfl, htr', -⟩
      · rcases cseg_endR hd hs w hP hJ with ⟨P', S', T', J', n', w', hs', hlt, e, hP', hJ', hfr⟩ |
            ⟨htT, -⟩ | ⟨htT, -⟩ | ⟨⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩, hev, hfl⟩
        · obtain ⟨d', hon2⟩ := onFN_start (cseg_chain hs')
          refine .inl ⟨S', w', n', d', e ▸ hms, ⟨_, _, _, _, hs', hon2, hP', hJ', cseg_trS hs'⟩,
            schg_of htU (cseg_trS hs') hfr, .inl hlt⟩
        · exact .inl ⟨U', w, n, 0, hms, ⟨_, _, _, _, hs, hon', hP, hJ, htT⟩, schg_of htU htT (FrRel.refl w),
            .inr ⟨rfl, by omega⟩⟩
        · exact .inl ⟨U', w, n, 0, hms, ⟨_, _, _, _, hs, hon', hP, hJ, htT⟩, schg_of htU htT (FrRel.refl w),
            .inr ⟨rfl, by omega⟩⟩
        · have eh := trC_heap htU w
          refine .inr (.inr (.inl ⟨U' w, hms, b1, b2, b3, by rw [b4, trC_fibers htU w], by rw [b5, trC_cbs htU w],
            ?_, ?_, ?_, ?_, ?_, hev, hfl⟩))
          · rw [b6, eh]; rfl
          · rw [b7, eh]; rfl
          · rw [b8, eh]; rfl
          · rw [eh]; exact b9
          · rw [eh]; exact b10
      · exact .inl ⟨U', w, n, m' + 1, hms, ⟨_, _, _, _, hs, hon', hP, hJ, htr'⟩, schg_of htU htr' (FrRel.refl w),
          .inr ⟨rfl, by omega⟩⟩

/-- The start of the script is a ranked position (rank `5 * s₀.length`, at the segment's end). -/
theorem cpr_init (hok0 : Ok []) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CM)) (H : Heap) (ho : H.out = []) :
    CPR o r s₀ sv Ok (5 * s₀.length) 0 (cBL o (sv []) (s₀.map Op.toVal)) ⟨.execR, cbs, fs, H⟩ :=
  ⟨_, _, _, _, .bnd [] s₀, .here _ _ 0 (.refl _), trivial, ⟨by simp only; rw [ho]; exact bk_init r s₀, hok0⟩,
    cBL_trC _ _ _⟩

end

/-! ## Ranked root positions after the join -/

section
variable {o : Nat} {r : Rule} {s₀ : List Op} (I : ChildI qHI o (specRun r [] s₀) (s₀.map Op.toVal))

/-- A root position after the join on a chain of rank `n`, `d` steps before its end. -/
def PPosR (n d : Nat) (V : DFr CM → LS) (φ : DFr CM) : Prop :=
  ∃ q P S T J, DSeg I q P S T J n ∧ OnFN (TrD childDone) P S V T d ∧ P φ ∧ J φ

theorem ppos_of_r {n d : Nat} {V : DFr CM → LS} {φ : DFr CM} (h : PPosR I n d V φ) : PPos I V φ := by
  obtain ⟨q, P, S, T, J, hs, hon, hP, hJ⟩ := h
  exact ⟨q, P, S, T, J, n, hs, onFN_onF hon, hP, hJ⟩

theorem dseg_pos {q : List Val} {P : DFr CM → Prop} {S T : DFr CM → LS} {J : DFr CM → Prop} {n : Nat}
    (h : DSeg I q P S T J n) : 1 ≤ n := by
  cases h <;> omega

theorem pposR_pos {n d : Nat} {V : DFr CM → LS} {φ : DFr CM} (h : PPosR I n d V φ) : 1 ≤ n := by
  obtain ⟨q, P, S, T, J, hs, -⟩ := h; exact dseg_pos I hs

/-- Each ranked position steps to a position of smaller rank, or is the root's end (as
`pnorm`). `V φ` may first be renamed to the start of a later chain (`V' φ'`, rank not higher). -/
theorem pnormR (V : DFr CM → LS) (φ : DFr CM) (n d : Nat) (hV : PPosR I n d V φ) :
    (∃ V' φ' n' d', V φ = V' φ' ∧ PPosR I n' d' V' φ' ∧ TrD childDone V' ∧ φ'.rt = φ.rt ∧ φ'.g = φ.g ∧
      φ'.H.ready = φ.H.ready ∧ φ'.H.broken = φ.H.broken ∧ φ'.H.timers = φ.H.timers ∧
      (n' < n ∨ (n' = n ∧ d' ≤ d)) ∧
      ∃ V'' d'', MS (V' φ') (V'' φ') ∧ PPosR I n' d'' V'' φ' ∧ d'' < d') ∨
    (∃ H, V φ = rootEnd H [φ.g, childDone] ∧ evs H.out = (specRun r [] s₀).1 ∧ (specRun r [] s₀).2 = false ∧
      H.ready = φ.H.ready ∧ H.broken = φ.H.broken ∧ H.timers = φ.H.timers) := by
  obtain ⟨q, P, S, T, J, hs, hon, hP, hJ⟩ := hV
  induction n using Nat.strongRecOn generalizing P S T J V φ d with
  | _ n ih =>
    rcases onFN_next hon with ⟨rfl, rfl⟩ | ⟨m, rfl, htr, V', hst, hon'⟩
    · rcases dseg_end I hs φ hP hJ with ⟨P', S', T', J', n', φ', hs', hlt, he, hP', hJ', h1, h2, h3, h4, h5⟩ | hend
      · obtain ⟨d', hon2⟩ := onFN_start (dseg_chain I hs')
        rcases ih n' hlt S' φ' d' P' S' T' J' hs' hon2 hP' hJ' with
          ⟨V2, φ2, n2, d2, e2, hp2, ht2, g1, g2, g3, g4, g5, hle, hrest⟩ | ⟨H, e2, hev, hfl, g3, g4, g5⟩
        · refine .inl ⟨V2, φ2, n2, d2, he.trans e2, hp2, ht2, ?_, ?_, ?_, ?_, ?_, .inl (by omega), hrest⟩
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
    · exact .inl ⟨V, φ, n, m + 1, rfl, ⟨q, P, S, T, J, hs, hon, hP, hJ⟩, htr, rfl, rfl, rfl, rfl, rfl,
        .inr ⟨rfl, Nat.le_refl _⟩, V', m, hst φ hP, ⟨q, P, S, T, J, hs, hon', hP, hJ⟩, by omega⟩

end

end CatsEffectInLean.Proofs.Phase8.QueueProgPos
