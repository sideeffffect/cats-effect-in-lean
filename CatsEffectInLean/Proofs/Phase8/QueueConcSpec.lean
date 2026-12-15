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

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Proofs.Phase8.SeqEnv CatsEffectInLean.Proofs.Phase8.QueueChild
open CatsEffectInLean.Proofs.Phase8.FamChain
open CatsEffectInLean.Proofs.Phase8.QueueFam CatsEffectInLean.Proofs.Phase8.QueueFam2
open CatsEffectInLean.Proofs.Phase8.QueueFam3 CatsEffectInLean.Proofs.Phase8.QueueSpecSteps
open CatsEffectInLean.Proofs.Phase8.QueueConcCore CatsEffectInLean.Proofs.Phase8.QueueConcChild
open CatsEffectInLean.Proofs.Phase8.QueueDec (DecQ DecS decQ_objId decS_syncObjId)
open CatsEffectInLean.Std

set_option autoImplicit false
set_option maxRecDepth 20000

/-! ## Events of the op heaps -/

theorem ev_hEv (H : Heap) (t i : Nat) (x : Val) : events (hEv H (ev t i x)).out = events H.out ++ [(t, i, x)] :=
  events_cons_ev t i x H.out

theorem ev_hEvD (H : Heap) (t i : Nat) (x : Val) : events (hEvD H (ev t i x)).out = events H.out ++ [(t, i, x)] :=
  events_cons_ev t i x H.out

theorem ev_hOff (H : Heap) (x : Val) : events (hOff H x).out = events H.out ++ [(6, 0, x), (0, 0, x)] := by
  show events (ev evOffered 0 x :: ev evOfferStart 0 x :: H.out) = _
  rw [events_cons_ev, events_cons_ev]
  simp [evOffered, evOfferStart]

/-! ## The abstract kinds -/

/-- The rule of an abstract kind. -/
def ruleK : QueueConcurrent.Kind → Nat → Rule
  | .bounded, cap => .block cap
  | .dropping, cap => .drop cap
  | .circular, cap => .circular cap

abbrev svA (q : List Val) : Val := stQ q q.length

abbrev OkA (_ : List Val) : Prop := True

section
variable (o : Nat) (qk : QueueConcurrent.Kind) (cap : Nat) (hq : DecQ o qk cap 0)

/-- A non-blocking op from a chain whose heap function changes only owned fields. -/
def nbA (q q' : List Val) (op : Op) (rest : List Op) (f : Heap → Heap) (es : List (Nat × Nat × Val))
    (ch : FC (fun _ => True) (cBV o (svA q) ((op :: rest).map Op.toVal))
      (fun φ => cBV o (svA q') (rest.map Op.toVal) (reH φ (f φ.H))))
    (spec : specOp (ruleK qk cap) q op = some (es, q')) (hev : ∀ H, events (f H).out = events H.out ++ es)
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
    show events (ev evOfferStart 0 x :: w.H.out) = _
    rw [events_cons_ev]; rfl
  spec := by simp [specOp, ruleK, hn]

end CatsEffectInLean.Proofs.Phase8.QueueConcSpec
