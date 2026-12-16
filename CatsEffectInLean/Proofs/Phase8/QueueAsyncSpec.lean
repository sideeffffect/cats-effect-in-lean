import CatsEffectInLean.Proofs.Phase8.QueueAsyncFam
import CatsEffectInLean.Proofs.Phase8.QueueConcSpec

/-!
# `std.Queue.Async.seqSpec` (track Q7, batch 8.12)

The dispatchers of the `Async` kinds (which op chain of `QueueAsyncFam.lean` applies at each
contents), the child interfaces, and the registered theorem
`asyncSeqSpec_proven : Props.Phase7.Queue.asyncSeqSpec`.

* `bounded(cap)` with `1 < cap < asyncLimit` (`BoundedAsyncQueue`, `Q:780-830`) and
  `dropping(cap)` with `1 < cap < asyncLimit` (`DroppingAsyncQueue`, `Q:832-868`): cells
  `svB q` (buffer, takers, offerers). `take` on an empty queue and `offer` on a full bounded
  queue block (one `IOCont` cell, `Blk1D`).
* `unbounded` (`UnboundedAsyncQueue`, `Q:870-1000`): cells `svU q` (buffer, takers). `take` on
  an empty queue blocks.
-/

namespace CatsEffectInLean.Proofs.Phase8.QueueAsyncSpec

open CatsEffectInLean.Proofs.Phase8.QueueHI (qHI)

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Proofs.Phase8.SeqEnv CatsEffectInLean.Proofs.Phase8.QueueChild
open CatsEffectInLean.Proofs.Phase8.FamChain
open CatsEffectInLean.Proofs.Phase8.QueueFam CatsEffectInLean.Proofs.Phase8.QueueFam2
open CatsEffectInLean.Proofs.Phase8.QueueFam3 CatsEffectInLean.Proofs.Phase8.QueueSpecSteps
open CatsEffectInLean.Proofs.Phase8.QueueConcCore CatsEffectInLean.Proofs.Phase8.QueueConcChild
open CatsEffectInLean.Proofs.Phase8.QueueFamL CatsEffectInLean.Proofs.Phase8.QueueAsyncFam
open CatsEffectInLean.Proofs.Phase8.QueueConcSpec (ev_hEv sh_hEv len_snoc)
open CatsEffectInLean.Proofs.Phase8.QueueDecA (DecA DecU decA_bObjId decU_uObjId)
open CatsEffectInLean.Std
open CatsEffectInLean.Std.QueueFactory (QKind)

set_option autoImplicit false
set_option maxRecDepth 20000

/-! ## Events and owned fields of the op heaps -/

theorem ev_hOffA (H : Heap) (x : Val) : evs (hOffA H x).out = evs H.out ++ [(6, 0, x), (0, 0, x)] := by
  show evs (ev evOffered 0 x :: ev evOfferStart 0 x :: H.out) = _
  rw [evs_cons_ev, evs_cons_ev]
  simp [evOffered, evOfferStart]

theorem sh_hOffA (x : Val) (H : Heap) : (hOffA H x).conts = H.conts ∧ (hOffA H x).ready = H.ready ∧
    (hOffA H x).broken = H.broken ∧ (hOffA H x).timers = H.timers ∧ (hOffA H x).handles = H.handles :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem hb_of (q : List Val) : unlistV (listV q) = some q := unlistV_listV q

theorem hn_of {q : List Val} {cap : Nat} (hn : q.length < cap) : ((unlistV (listV q)).getD []).length < cap := by
  simpa [unlistV_listV] using hn

theorem hn_of_not {q : List Val} {cap : Nat} (hn : ¬ q.length < cap) :
    ¬ ((unlistV (listV q)).getD []).length < cap := by
  simpa [unlistV_listV] using hn

/-! ## The bounded kinds (`BoundedAsyncQueue`, `DroppingAsyncQueue`) -/

/-- The rule of a bounded `Async` kind. -/
def ruleB : QueueAsync.BKind → Nat → Rule
  | .bounded, cap => .block cap
  | .dropping, cap => .drop cap

abbrev OkT (_ : List Val) : Prop := True

section
variable (o : Nat) (k : QueueAsync.BKind) (cap : Nat) (hq : DecA o k cap 0)

/-- A non-blocking op from a chain whose heap function changes only owned fields. -/
def nbB (q q' : List Val) (op : Op) (rest : List Op) (f : Heap → Heap) (es : List (Nat × Nat × Val))
    (ch : FC (fun _ => True) (cBL o (svB q) ((op :: rest).map Op.toVal))
      (fun φ => cBL o (svB q') (rest.map Op.toVal) (reH φ (f φ.H))))
    (spec : specOp (ruleB k cap) q op = some (es, q')) (hev : ∀ H, evs (f H).out = evs H.out ++ es)
    (sh : ∀ H, (f H).conts = H.conts ∧ (f H).ready = H.ready ∧ (f H).broken = H.broken ∧
      (f H).timers = H.timers ∧ (f H).handles = H.handles) :
    NBD o (ruleB k cap) svB OkT q op rest :=
  { q' := q', f := f, es := es, ch := ch, spec := spec, ev := hev, sh := sh, ok := trivial }

/-- `take` on an empty bounded `Async` queue. -/
def bTakeBlk (rest : List Op) : Blk1D o (ruleB k cap) svB [] .take rest where
  B := bTakeB o k cap hq (listV []) (hb_of []) (rest.map Op.toVal)
  D := bTakeD o k cap hq (listV []) (hb_of []) (rest.map Op.toVal)
  hA := bTakeA_F o k cap hq (listV []) (hb_of []) (rest.map Op.toVal)
  hB := bTakeB_F o k cap hq (listV []) (hb_of []) (rest.map Op.toVal)
  tB := fun _ => ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  dF := fun _ _ hc => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_of_eq rfl, rootKeep_set hc rfl⟩
  dOut := fun _ _ => by simp [blockEvs]; rfl
  spec := rfl

end

/-- `offer x` on a full `BoundedAsyncQueue`. -/
def bOfferBlk (o cap : Nat) (hq : DecA o .bounded cap 0) (q : List Val) (hn : ¬ q.length < cap) (x : Val)
    (rest : List Op) : Blk1D o (ruleB .bounded cap) svB q (.offer x) rest where
  B := bOfferB o cap hq (listV q) (hn_of_not hn) x (rest.map Op.toVal)
  D := bOfferD o cap hq (listV q) (hn_of_not hn) x (rest.map Op.toVal)
  hA := bOfferA_F o cap hq (listV q) (hn_of_not hn) x (rest.map Op.toVal)
  hB := bOfferB_F o cap hq (listV q) (hn_of_not hn) x (rest.map Op.toVal)
  tB := fun _ => ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  dF := fun _ _ hc => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_of_eq rfl, rootKeep_set hc rfl⟩
  dOut := fun _ w => by
    show evs (ev evOfferStart 0 x :: w.H.out) = _
    rw [evs_cons_ev]; rfl
  spec := by simp [specOp, ruleB, hn]

section
variable (o : Nat) (k : QueueAsync.BKind) (cap : Nat) (hq : DecA o k cap 0)

include hq in
/-- The dispatcher of the bounded `Async` kinds. -/
theorem dispB : Disp o (ruleB k cap) svB OkT := by
  intro q op rest _ hc
  cases op with
  | offer x =>
    by_cases hn : q.length < cap
    · cases k with
      | bounded =>
        exact .inl ⟨nbB o .bounded cap q (q ++ [x]) (.offer x) rest (fun H => hOffA H x) [(6, 0, x), (0, 0, x)]
          (b_offer_room_aux o cap hq (listV q) q (hb_of q) (hn_of hn) x (rest.map Op.toVal))
          (by simp [specOp, ruleB, hn]) (fun H => ev_hOffA H x) (sh_hOffA x)⟩
      | dropping =>
        exact .inl ⟨nbB o .dropping cap q (q ++ [x]) (.offer x) rest (fun H => hOffA H x) [(6, 0, x), (0, 0, x)]
          (d_offer_room_aux o cap hq (listV q) q (hb_of q) (hn_of hn) x (rest.map Op.toVal))
          (by simp [specOp, ruleB, hn]) (fun H => ev_hOffA H x) (sh_hOffA x)⟩
    · cases k with
      | bounded => exact .inr (.inr ⟨bOfferBlk o cap hq q hn x rest⟩)
      | dropping =>
        exact .inl ⟨nbB o .dropping cap q q (.offer x) rest (fun H => hOffA H x) [(6, 0, x), (0, 0, x)]
          (d_offer_full_aux o cap hq (listV q) (hn_of_not hn) x (rest.map Op.toVal))
          (by simp [specOp, ruleB, hn]) (fun H => ev_hOffA H x) (sh_hOffA x)⟩
  | tryOffer x =>
    by_cases hn : q.length < cap
    · exact .inl ⟨nbB o k cap q (q ++ [x]) (.tryOffer x) rest
        (fun H => hEv H (ev evTryOffered 0 (.pair x (.bool true)))) [(evTryOffered, 0, .pair x (.bool true))]
        (b_tryOffer_room_aux o k cap hq (listV q) q (hb_of q) (hn_of hn) x (rest.map Op.toVal))
        (by cases k <;> simp [specOp, ruleB, hn, evTryOffered]) (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
    · exact .inl ⟨nbB o k cap q q (.tryOffer x) rest
        (fun H => hEv H (ev evTryOffered 0 (.pair x (.bool false)))) [(evTryOffered, 0, .pair x (.bool false))]
        (b_tryOffer_full_aux o k cap hq (listV q) (hn_of_not hn) x (rest.map Op.toVal))
        (by cases k <;> simp [specOp, ruleB, hn, evTryOffered]) (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
  | take =>
    cases q with
    | nil => exact .inr (.inr ⟨bTakeBlk o k cap hq rest⟩)
    | cons a q' =>
      exact .inl ⟨nbB o k cap (a :: q') q' .take rest (fun H => hEv H (ev evTook 0 a)) [(evTook, 0, a)]
        (b_take_some_aux o k cap hq (listV (a :: q')) a q' (hb_of _) (rest.map Op.toVal)) rfl
        (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
  | tryTake =>
    cases q with
    | nil =>
      exact .inl ⟨nbB o k cap [] [] .tryTake rest (fun H => hEv H (ev evTryTook 0 .none)) [(evTryTook, 0, .none)]
        (b_tryTake_none_aux o k cap hq (listV []) (hb_of []) (rest.map Op.toVal)) rfl
        (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
    | cons a q' =>
      exact .inl ⟨nbB o k cap (a :: q') q' .tryTake rest (fun H => hEv H (ev evTryTook 0 (.some a)))
        [(evTryTook, 0, .some a)]
        (b_tryTake_some_aux o k cap hq (listV (a :: q')) a q' (hb_of _) (rest.map Op.toVal)) rfl
        (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
  | size =>
    exact .inl ⟨nbB o k cap q q .size rest (fun H => hEv H (ev evSize 0 (.nat q.length))) [(evSize, 0, .nat q.length)]
      (b_size_aux o k cap hq (listV q) q (hb_of q) (rest.map Op.toVal)) rfl (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
  | cede => exact absurd rfl hc

/-- The child interface of a bounded `Async` kind. -/
def childB (s₀ : List Op) : ChildI qHI o (specRun (ruleB k cap) [] s₀) (s₀.map Op.toVal) :=
  mkChildI (dispB o k cap hq) trivial
    (fun a q c _ => ⟨trivial, b_dr_some_aux o k cap hq c (listV (a :: q)) a q (hb_of _)⟩)
    (fun c _ => b_dr_none_aux o k cap hq c (listV []) (hb_of []))

end

/-! ## The unbounded kind (`UnboundedAsyncQueue`) -/

section
variable (o : Nat) (hq : DecU o 0)

/-- A non-blocking op of the unbounded `Async` queue. -/
def nbU (q q' : List Val) (op : Op) (rest : List Op) (f : Heap → Heap) (es : List (Nat × Nat × Val))
    (ch : FC (fun _ => True) (cBL o (svU q) ((op :: rest).map Op.toVal))
      (fun φ => cBL o (svU q') (rest.map Op.toVal) (reH φ (f φ.H))))
    (spec : specOp .unbounded q op = some (es, q')) (hev : ∀ H, evs (f H).out = evs H.out ++ es)
    (sh : ∀ H, (f H).conts = H.conts ∧ (f H).ready = H.ready ∧ (f H).broken = H.broken ∧
      (f H).timers = H.timers ∧ (f H).handles = H.handles) :
    NBD o .unbounded svU OkT q op rest :=
  { q' := q', f := f, es := es, ch := ch, spec := spec, ev := hev, sh := sh, ok := trivial }

/-- `take` on an empty unbounded `Async` queue. -/
def uTakeBlk (rest : List Op) : Blk1D o .unbounded svU [] .take rest where
  B := uTakeB o hq (listV []) (hb_of []) (rest.map Op.toVal)
  D := uTakeD o hq (listV []) (hb_of []) (rest.map Op.toVal)
  hA := uTakeA_F o hq (listV []) (hb_of []) (rest.map Op.toVal)
  hB := uTakeB_F o hq (listV []) (hb_of []) (rest.map Op.toVal)
  tB := fun _ => ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩
  dF := fun _ _ hc => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_of_eq rfl, rootKeep_set hc rfl⟩
  dOut := fun _ _ => by simp [blockEvs]; rfl
  spec := rfl

include hq in
/-- The dispatcher of the unbounded `Async` kind. -/
theorem dispU : Disp o .unbounded svU OkT := by
  intro q op rest _ hc
  cases op with
  | offer x =>
    exact .inl ⟨nbU o q (q ++ [x]) (.offer x) rest (fun H => hOffA H x) [(6, 0, x), (0, 0, x)]
      (u_offer_aux o hq (listV q) q (hb_of q) x (rest.map Op.toVal)) rfl (fun H => ev_hOffA H x) (sh_hOffA x)⟩
  | tryOffer x =>
    exact .inl ⟨nbU o q (q ++ [x]) (.tryOffer x) rest
      (fun H => hEv H (ev evTryOffered 0 (.pair x (.bool true)))) [(evTryOffered, 0, .pair x (.bool true))]
      (u_tryOffer_aux o hq (listV q) q (hb_of q) x (rest.map Op.toVal)) rfl
      (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
  | take =>
    cases q with
    | nil => exact .inr (.inr ⟨uTakeBlk o hq rest⟩)
    | cons a q' =>
      exact .inl ⟨nbU o (a :: q') q' .take rest (fun H => hEv H (ev evTook 0 a)) [(evTook, 0, a)]
        (u_take_some_aux o hq (listV (a :: q')) a q' (hb_of _) (rest.map Op.toVal)) rfl
        (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
  | tryTake =>
    cases q with
    | nil =>
      exact .inl ⟨nbU o [] [] .tryTake rest (fun H => hEv H (ev evTryTook 0 .none)) [(evTryTook, 0, .none)]
        (u_tryTake_none_aux o hq (listV []) (hb_of []) (rest.map Op.toVal)) rfl
        (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
    | cons a q' =>
      exact .inl ⟨nbU o (a :: q') q' .tryTake rest (fun H => hEv H (ev evTryTook 0 (.some a)))
        [(evTryTook, 0, .some a)]
        (u_tryTake_some_aux o hq (listV (a :: q')) a q' (hb_of _) (rest.map Op.toVal)) rfl
        (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
  | size =>
    exact .inl ⟨nbU o q q .size rest (fun H => hEv H (ev evSize 0 (.nat q.length))) [(evSize, 0, .nat q.length)]
      (u_size_aux o hq (listV q) q (hb_of q) (rest.map Op.toVal)) rfl (fun H => ev_hEv H _ _ _) (sh_hEv _)⟩
  | cede => exact absurd rfl hc

/-- The child interface of the unbounded `Async` kind. -/
def childU (s₀ : List Op) : ChildI qHI o (specRun .unbounded [] s₀) (s₀.map Op.toVal) :=
  mkChildI (dispU o hq) trivial
    (fun a q c _ => ⟨trivial, u_dr_some_aux o hq c (listV (a :: q)) a q (hb_of _)⟩)
    (fun c _ => u_dr_none_aux o hq c (listV []) (hb_of []))

end

/-! ## The registered theorem -/

/-- Every run of the harness on an `Async` kind meets `QQ` (the strict trace `evs` and the
summary of the sequential specification). -/
theorem asyncQQ (k : QKind) (s : List Op) (hk : AsyncAny k) (ob : Obs)
    (hrun : runs k [s] [] (.join [0]) ob) : QQ (specRun (ruleOf k) [] s) ob := by
  change outcomesP {} cmm qHI.env _ ob at hrun
  rcases hk with (⟨cap, h1, h2, rfl⟩ | rfl) | ⟨cap, h1, h2, rfl⟩
  · have hr : ruleOf (.bounded cap) = ruleB .bounded cap := by
      simp [ruleOf, ruleB]; omega
    have hn1 : ¬ cap ≤ 1 := by omega
    have hc : (decide (1 < cap) && decide (cap < QueueFactory.asyncLimit)) = true := by simp [h1, h2]
    rw [hr]
    exact outcomes_of_child (childB _ .bounded cap (decA_bObjId .bounded cap 0) s) _
      (root_init_bounded_A0 cap hn1 hc s) ob hrun
  · exact outcomes_of_child (childU _ (decU_uObjId 0) s) _ (root_init_unbounded_A0 s) ob hrun
  · have hn1 : ¬ cap ≤ 1 := by omega
    have hc : (decide (1 < cap) && decide (cap < QueueFactory.asyncLimit)) = true := by simp [h1, h2]
    exact outcomes_of_child (childB _ .dropping cap (decA_bObjId .dropping cap 0) s) _
      (root_init_dropping_A0 cap hn1 hc s) ob hrun

/-- **`std.Queue.Async.seqSpec`.** One script on a fresh `Async` queue of any kind
(`bounded(cap)` and `dropping(cap)` with `1 < cap < asyncLimit`, `unbounded`) gives exactly
the events of the sequential specification, and blocks exactly when it says so. -/
theorem asyncSeqSpec_proven : CatsEffectInLean.Props.Phase7.Queue.asyncSeqSpec :=
  fun k s hk ob hrun => qq_seq (asyncQQ k s hk ob hrun)

end CatsEffectInLean.Proofs.Phase8.QueueAsyncSpec
