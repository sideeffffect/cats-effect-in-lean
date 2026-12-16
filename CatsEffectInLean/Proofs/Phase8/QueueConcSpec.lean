import CatsEffectInLean.Proofs.Phase8.QueueConcChild

/-!
# `std.Queue.Concurrent.seqSpec` (track Q6, batch 8.11)

The dispatchers of the `Concurrent` kinds (which op chain of `QueueFam.lean`/`QueueFam2.lean`
applies at each contents), the child interfaces, and the registered theorem
`concSeqSpec_proven : Props.Phase7.Queue.concSeqSpec`.

* `bounded(cap)` (`boundedForConcurrent`, and `unboundedForConcurrent` = `bounded(Int.MaxValue)`),
  `dropping(cap)`, `circularBuffer(cap)`: the abstract queue with state value
  `stQ q q.length` (`QueueFam.cBF`); `offer` on a full bounded queue and `take` on an empty
  queue block.
* `synchronous`: the state is always empty (`sv0`); `offer` and `take` always block.
-/

namespace CatsEffectInLean.Proofs.Phase8.QueueConcSpec

open CatsEffectInLean.Proofs.Phase8.QueueHI (qHI)

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Proofs.Phase8.SeqEnv CatsEffectInLean.Proofs.Phase8.QueueChild
open CatsEffectInLean.Proofs.Phase8.FamChain
open CatsEffectInLean.Proofs.Phase8.QueueFam CatsEffectInLean.Proofs.Phase8.QueueFam2
open CatsEffectInLean.Proofs.Phase8.QueueFam3 CatsEffectInLean.Proofs.Phase8.QueueSpecSteps
open CatsEffectInLean.Proofs.Phase8.QueueConcCore CatsEffectInLean.Proofs.Phase8.QueueConcChild
open CatsEffectInLean.Proofs.Phase8.QueueFamL
open CatsEffectInLean.Proofs.Phase8.QueueDec (DecQ DecS decQ_objId decS_syncObjId)
open CatsEffectInLean.Std
open CatsEffectInLean.Std.QueueFactory (QKind)

set_option autoImplicit false
set_option maxRecDepth 20000

/-! ## Events of the op heaps -/

theorem ev_hEv (H : Heap) (t i : Nat) (x : Val) : evs (hEv H (ev t i x)).out = evs H.out ++ [(t, i, x)] :=
  evs_cons_ev t i x H.out

theorem ev_hEvD (H : Heap) (t i : Nat) (x : Val) : evs (hEvD H (ev t i x)).out = evs H.out ++ [(t, i, x)] :=
  evs_cons_ev t i x H.out

theorem ev_hOff (H : Heap) (x : Val) : evs (hOff H x).out = evs H.out ++ [(6, 0, x), (0, 0, x)] := by
  show evs (ev evOffered 0 x :: ev evOfferStart 0 x :: H.out) = _
  rw [evs_cons_ev, evs_cons_ev]
  simp [evOffered, evOfferStart]

/-! ## The abstract kinds -/

/-- The rule of an abstract kind. -/
def ruleK : QueueConcurrent.Kind → Nat → Rule
  | .bounded, cap => .block cap
  | .dropping, cap => .drop cap
  | .circular, cap => .circular cap

abbrev svA (q : List Val) : List Val := [stQ q q.length]

abbrev OkA (_ : List Val) : Prop := True

section
variable (o : Nat) (qk : QueueConcurrent.Kind) (cap : Nat) (hq : DecQ o qk cap 0)

/-- A non-blocking op from a chain whose heap function changes only owned fields. -/
def nbA (q q' : List Val) (op : Op) (rest : List Op) (f : Heap → Heap) (es : List (Nat × Nat × Val))
    (ch : FC (fun _ => True) (cBL o (svA q) ((op :: rest).map Op.toVal))
      (fun φ => cBL o (svA q') (rest.map Op.toVal) (reH φ (f φ.H))))
    (spec : specOp (ruleK qk cap) q op = some (es, q')) (hev : ∀ H, evs (f H).out = evs H.out ++ es)
    (sh : ∀ H, (f H).conts = H.conts ∧ (f H).ready = H.ready ∧ (f H).broken = H.broken ∧
      (f H).timers = H.timers ∧ (f H).handles = H.handles) :
    NBD o (ruleK qk cap) svA OkA q op rest :=
  { q' := q', f := f, es := es, ch := ch, spec := spec, ev := hev, sh := sh, ok := trivial }

theorem len_snoc (q : List Val) (x : Val) : (q ++ [x]).length = q.length + 1 := by simp

/-- `take` on an empty abstract queue. -/
def takeBlk (rest : List Op) : BlkD o (ruleK qk cap) svA [] .take rest where
  B := takeB o qk cap hq 0 (rest.map Op.toVal)
  C := takeC o qk cap hq 0 (rest.map Op.toVal)
  D := takeD o qk cap hq 0 (rest.map Op.toVal)
  hA := takeA_F o qk cap hq 0 (rest.map Op.toVal)
  hB := takeB_F o qk cap hq 0 (rest.map Op.toVal)
  hC := takeC_F o qk cap hq 0 (rest.map Op.toVal)
  tB := fun _ => ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  tC := fun _ _ => ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  dF := fun _ _ _ hc => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_of_eq rfl, rootKeep_set hc rfl⟩
  dOut := fun _ _ _ => by simp [blockEvs]; rfl
  spec := rfl

end

/-- `offer x` on a full bounded queue. -/
def offerBlk (o cap : Nat) (hq : DecQ o .bounded cap 0) (q : List Val) (hn : ¬ q.length < cap) (x : Val)
    (rest : List Op) : BlkD o (ruleK .bounded cap) svA q (.offer x) rest where
  B := offerB o cap hq q q.length hn x (rest.map Op.toVal)
  C := offerC o cap hq q q.length hn x (rest.map Op.toVal)
  D := offerD o cap hq q q.length hn x (rest.map Op.toVal)
  hA := offerA_F o cap hq q q.length hn x (rest.map Op.toVal)
  hB := offerB_F o cap hq q q.length hn x (rest.map Op.toVal)
  hC := offerC_F o cap hq q q.length hn x (rest.map Op.toVal)
  tB := fun _ => ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  tC := fun _ _ => ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  dF := fun _ _ _ hc => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_of_eq rfl, rootKeep_set hc rfl⟩
  dOut := fun _ _ w => by
    show evs (ev evOfferStart 0 x :: w.H.out) = _
    rw [evs_cons_ev]; rfl
  spec := by simp [specOp, ruleK, hn]

section
variable (o : Nat) (qk : QueueConcurrent.Kind) (cap : Nat) (hq : DecQ o qk cap 0)

theorem sh_hEv (e : Val) (H : Heap) : (hEv H e).conts = H.conts ∧ (hEv H e).ready = H.ready ∧
    (hEv H e).broken = H.broken ∧ (hEv H e).timers = H.timers ∧ (hEv H e).handles = H.handles :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sh_hEvD (e : Val) (H : Heap) : (hEvD H e).conts = H.conts ∧ (hEvD H e).ready = H.ready ∧
    (hEvD H e).broken = H.broken ∧ (hEvD H e).timers = H.timers ∧ (hEvD H e).handles = H.handles :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sh_hOff (x : Val) (H : Heap) : (hOff H x).conts = H.conts ∧ (hOff H x).ready = H.ready ∧
    (hOff H x).broken = H.broken ∧ (hOff H x).timers = H.timers ∧ (hOff H x).handles = H.handles :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem cons_of_full {q : List Val} (hcap : 1 ≤ cap) (hn : ¬ q.length < cap) : ∃ a q', q = a :: q' := by
  cases q with
  | nil => simp at hn; omega
  | cons a q' => exact ⟨a, q', rfl⟩

include hq in
/-- The dispatcher of the abstract kinds. -/
theorem dispA (hcap : 1 ≤ cap) : Disp o (ruleK qk cap) svA OkA := by
  intro q op rest _ hc
  cases op with
  | offer x =>
    by_cases hn : q.length < cap
    · refine .inl ⟨nbA o qk cap q (q ++ [x]) (.offer x) rest (fun H => hOff H x) [(6, 0, x), (0, 0, x)] ?_ ?_
        (fun H => ev_hOff H x) (sh_hOff x)⟩
      · simp only [svA, len_snoc]; exact offer_room_F o qk cap hq q q.length hn x (rest.map Op.toVal)
      · cases qk <;> simp [specOp, ruleK, hn]
    · cases qk with
      | bounded => exact .inr (.inl ⟨offerBlk o cap hq q hn x rest⟩)
      | dropping =>
        refine .inl ⟨nbA o .dropping cap q q (.offer x) rest (fun H => hOff H x) [(6, 0, x), (0, 0, x)]
          (offer_full_dropping_F o cap hq q q.length hn x (rest.map Op.toVal)) ?_ (fun H => ev_hOff H x) (sh_hOff x)⟩
        simp [specOp, ruleK, hn]
      | circular =>
        obtain ⟨a, q', rfl⟩ := cons_of_full cap hcap hn
        refine .inl ⟨nbA o .circular cap (a :: q') (q' ++ [x]) (.offer x) rest (fun H => hOff H x)
          [(6, 0, x), (0, 0, x)] ?_ ?_ (fun H => ev_hOff H x) (sh_hOff x)⟩
        · simp only [svA, len_snoc]
          exact offer_full_circular_F o cap hq a q' (q'.length + 1) hn x (rest.map Op.toVal)
        · have h' : cap ≤ q'.length + 1 := by simp at hn; omega
          simp [specOp, ruleK, h']
  | tryOffer x =>
    by_cases hn : q.length < cap
    · refine .inl ⟨nbA o qk cap q (q ++ [x]) (.tryOffer x) rest
        (fun H => hEv H (ev evTryOffered 0 (.pair x (.bool true)))) [(evTryOffered, 0, .pair x (.bool true))] ?_ ?_
        (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
      · simp only [svA, len_snoc]; exact tryOffer_room_F o qk cap hq q q.length hn x (rest.map Op.toVal)
      · cases qk <;> simp [specOp, ruleK, hn, evTryOffered]
    · cases qk with
      | bounded =>
        refine .inl ⟨nbA o .bounded cap q q (.tryOffer x) rest
          (fun H => hEv H (ev evTryOffered 0 (.pair x (.bool false)))) [(evTryOffered, 0, .pair x (.bool false))]
          (tryOffer_full_bounded_F o cap hq q q.length hn x (rest.map Op.toVal)) ?_ (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
        simp [specOp, ruleK, hn, evTryOffered]
      | dropping =>
        refine .inl ⟨nbA o .dropping cap q q (.tryOffer x) rest
          (fun H => hEv H (ev evTryOffered 0 (.pair x (.bool false)))) [(evTryOffered, 0, .pair x (.bool false))]
          (tryOffer_full_dropping_F o cap hq q q.length hn x (rest.map Op.toVal)) ?_ (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
        simp [specOp, ruleK, hn, evTryOffered]
      | circular =>
        obtain ⟨a, q', rfl⟩ := cons_of_full cap hcap hn
        refine .inl ⟨nbA o .circular cap (a :: q') (q' ++ [x]) (.tryOffer x) rest
          (fun H => hEv H (ev evTryOffered 0 (.pair x (.bool true)))) [(evTryOffered, 0, .pair x (.bool true))] ?_ ?_
          (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
        · simp only [svA, len_snoc]
          exact tryOffer_full_circular_F o cap hq a q' (q'.length + 1) hn x (rest.map Op.toVal)
        · have h' : cap ≤ q'.length + 1 := by simp at hn; omega
          simp [specOp, ruleK, h', evTryOffered]
  | take =>
    cases q with
    | nil => exact .inr (.inl ⟨takeBlk o qk cap hq rest⟩)
    | cons a q' =>
      exact .inl ⟨nbA o qk cap (a :: q') q' .take rest (fun H => hEvD H (ev evTook 0 a)) [(evTook, 0, a)]
        (take_some_F o qk cap hq a q' q'.length (rest.map Op.toVal)) rfl (fun H => ev_hEvD H _ _ _) (sh_hEvD _)⟩
  | tryTake =>
    cases q with
    | nil =>
      exact .inl ⟨nbA o qk cap [] [] .tryTake rest (fun H => hEv H (ev evTryTook 0 .none)) [(evTryTook, 0, .none)]
        (tryTake_none_F o qk cap hq 0 (rest.map Op.toVal)) rfl (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
    | cons a q' =>
      exact .inl ⟨nbA o qk cap (a :: q') q' .tryTake rest (fun H => hEv H (ev evTryTook 0 (.some a)))
        [(evTryTook, 0, .some a)] (tryTake_some_F o qk cap hq a q' q'.length (rest.map Op.toVal)) rfl
        (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
  | size =>
    exact .inl ⟨nbA o qk cap q q .size rest (fun H => hEv H (ev evSize 0 (.nat q.length))) [(evSize, 0, .nat q.length)]
      (size_F o qk cap hq q q.length (rest.map Op.toVal)) rfl (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
  | cede => exact absurd rfl hc

/-- The child interface of an abstract kind. -/
def childA (s₀ : List Op) (hcap : 1 ≤ cap) : ChildI qHI o (specRun (ruleK qk cap) [] s₀) (s₀.map Op.toVal) :=
  mkChildI (dispA o qk cap hq hcap) trivial
    (fun a q c _ => ⟨trivial, dr_some_D o qk cap hq c a q q.length⟩)
    (fun c _ => dr_none_D o qk cap hq c 0)

end

/-! ## The synchronous kind -/

abbrev svS (_ : List Val) : List Val := [sv0]

abbrev OkS (q : List Val) : Prop := q = []

section
variable (o : Nat) (hq : DecS o 0)

/-- A non-blocking op of the synchronous queue. -/
def nbS (op : Op) (rest : List Op) (f : Heap → Heap) (es : List (Nat × Nat × Val))
    (ch : FC (fun _ => True) (cBL o [sv0] ((op :: rest).map Op.toVal))
      (fun φ => cBL o [sv0] (rest.map Op.toVal) (reH φ (f φ.H))))
    (spec : specOp .sync [] op = some (es, [])) (hev : ∀ H, evs (f H).out = evs H.out ++ es)
    (sh : ∀ H, (f H).conts = H.conts ∧ (f H).ready = H.ready ∧ (f H).broken = H.broken ∧
      (f H).timers = H.timers ∧ (f H).handles = H.handles) :
    NBD o .sync svS OkS [] op rest :=
  { q' := [], f := f, es := es, ch := ch, spec := spec, ev := hev, sh := sh, ok := rfl }

/-- Synchronous `offer x`. -/
def sOfferBlk (x : Val) (rest : List Op) : BlkD o .sync svS [] (.offer x) rest where
  B := sOfferB o hq x (rest.map Op.toVal)
  C := sOfferC o hq x (rest.map Op.toVal)
  D := sOfferD o hq x (rest.map Op.toVal)
  hA := sOfferA_F o hq x (rest.map Op.toVal)
  hB := sOfferB_F o hq x (rest.map Op.toVal)
  hC := sOfferC_F o hq x (rest.map Op.toVal)
  tB := fun _ => ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  tC := fun _ _ => ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  dF := fun _ _ _ hc => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_of_eq rfl, rootKeep_set hc rfl⟩
  dOut := fun _ _ w => by
    show evs (ev evOfferStart 0 x :: w.H.out) = _
    rw [evs_cons_ev]; rfl
  spec := rfl

/-- Synchronous `take`. -/
def sTakeBlk (rest : List Op) : BlkD o .sync svS [] .take rest where
  B := sTakeB o hq (rest.map Op.toVal)
  C := sTakeC o hq (rest.map Op.toVal)
  D := sTakeD o hq (rest.map Op.toVal)
  hA := sTakeA_F o hq (rest.map Op.toVal)
  hB := sTakeB_F o hq (rest.map Op.toVal)
  hC := sTakeC_F o hq (rest.map Op.toVal)
  tB := fun _ => ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  tC := fun _ _ => ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  dF := fun _ _ _ hc => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_of_eq rfl, rootKeep_set hc rfl⟩
  dOut := fun _ _ _ => by simp [blockEvs]; rfl
  spec := rfl

include hq in
/-- The dispatcher of the synchronous kind. -/
theorem dispS : Disp o .sync svS OkS := by
  intro q op rest h0 hc
  subst h0
  cases op with
  | offer x => exact .inr (.inl ⟨sOfferBlk o hq x rest⟩)
  | tryOffer x =>
    exact .inl ⟨nbS o (.tryOffer x) rest (fun H => hEv H (ev evTryOffered 0 (.pair x (.bool false))))
      [(evTryOffered, 0, .pair x (.bool false))] (s_tryOffer_F o hq x (rest.map Op.toVal)) rfl
      (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
  | take => exact .inr (.inl ⟨sTakeBlk o hq rest⟩)
  | tryTake =>
    exact .inl ⟨nbS o .tryTake rest (fun H => hEv H (ev evTryTook 0 .none)) [(evTryTook, 0, .none)]
      (s_tryTake_F o hq (rest.map Op.toVal)) rfl (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
  | size =>
    exact .inl ⟨nbS o .size rest (fun H => hEv H (ev evSize 0 (.nat 0))) [(evSize, 0, .nat 0)]
      (s_size_F o hq (rest.map Op.toVal)) rfl (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
  | cede => exact absurd rfl hc

/-- The child interface of the synchronous kind. -/
def childS (s₀ : List Op) : ChildI qHI o (specRun .sync [] s₀) (s₀.map Op.toVal) :=
  mkChildI (dispS o hq) rfl
    (fun _ _ _ h => nomatch h)
    (fun c _ => s_dr_none_D o hq c)

end

/-! ## The registered theorem -/

open CatsEffectInLean.Props.Phase7.Queue (ConcAny ConcKeep) in
/-- Every run of the harness on a `Concurrent` kind meets `QQ` (the strict trace `evs` and the
summary of the sequential specification). -/
theorem concQQ (k : QKind) (s : List Op) (hk : ConcAny k) (ob : Obs)
    (hrun : runs k [s] [] (.join [0]) ob) : QQ (specRun (ruleOf k) [] s) ob := by
  change outcomesP {} cmm qHI.env _ ob at hrun
  rcases hk with (⟨cap, hcap, rfl⟩ | rfl | rfl) | ⟨cap, hcap, rfl | rfl⟩
  · have hc : ¬ (QueueConcurrent.Kind.bounded == QueueConcurrent.Kind.bounded && cap == 0) = true := by
      simp; omega
    exact outcomes_of_child (childA _ .bounded cap (decQ_objId .bounded cap 0) s hcap) _
      (root_init_boundedConc_A0 cap hc s) ob hrun
  · exact outcomes_of_child
      (childA _ .bounded QueueFactory.intMax (decQ_objId .bounded QueueFactory.intMax 0) s
        (by simp [QueueFactory.intMax])) _
      (root_init_unboundedConc_A0 s) ob hrun
  · exact outcomes_of_child (childS _ (decS_syncObjId 0) s) _ (root_init_synchronous_A0 s) ob hrun
  · exact outcomes_of_child (childA _ .dropping cap (decQ_objId .dropping cap 0) s hcap) _
      (root_init_droppingConc_A0 cap s) ob hrun
  · exact outcomes_of_child (childA _ .circular cap (decQ_objId .circular cap 0) s hcap) _
      (root_init_circular_A0 cap s) ob hrun

open CatsEffectInLean.Props.Phase7.Queue (ConcAny ConcKeep) in
/-- **`std.Queue.Concurrent.seqSpec`.** One script on a fresh `Concurrent` queue of any kind
(`bounded(cap ≥ 1)`, `unbounded`, `synchronous`, `dropping(cap ≥ 1)`, `circularBuffer(cap ≥ 1)`)
gives exactly the events of the sequential specification, and blocks exactly when it says so. -/
theorem concSeqSpec_proven : CatsEffectInLean.Props.Phase7.Queue.concSeqSpec :=
  fun k s hk ob hrun => qq_seq (concQQ k s hk ob hrun)

end CatsEffectInLean.Proofs.Phase8.QueueConcSpec
