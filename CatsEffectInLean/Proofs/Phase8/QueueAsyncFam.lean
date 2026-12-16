import Lean
import CatsEffectInLean.Proofs.Phase8.QueueFamL
import CatsEffectInLean.Proofs.Phase8.QueueDecA

/-!
# Child op chains of the `Async` queues in frame form (track Q7, batch 8.12)

`BoundedAsyncQueue`, `DroppingAsyncQueue` (cells: buffer, takers, offerers) and
`UnboundedAsyncQueue` (cells: buffer, takers), `Std/QueueAsync.lean`. At a script boundary the
buffer cell holds the contents `q` and the waiter lists are empty (`T0`). Each op that does not
block is one chain (`FC`) from the boundary to the next boundary; an op that blocks (`take` on an
empty queue, `offer` on a full `BoundedAsyncQueue`) is two chains cut at the cont cell of its
`IOCont`, to a suspended state at `EndFiber`.

The chains use a free buffer value `bv` with the decoder fact `unlistV bv = some q` (a value
`listV q` in the state would block the kernel, `wiki/lean/kernel-evaluation.md`); the `*_F`
forms put `bv = listV q`. The object id is free with the decoder equations `DecA`/`DecU`
(`QueueDecA`).
-/

namespace CatsEffectInLean.Proofs.Phase8.QueueAsyncFam

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Proofs.Phase8.SeqEnv CatsEffectInLean.Proofs.Phase8.QueueChild
open CatsEffectInLean.Proofs.Phase8.FamChain CatsEffectInLean.Proofs.Phase8.FamSymRun
open CatsEffectInLean.Proofs.Phase8.QueueFam CatsEffectInLean.Proofs.Phase8.QueueFamL
open CatsEffectInLean.Proofs.Phase8.QueueDecA (DecA DecU)
open CatsEffectInLean.Std

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

-- The end of an op chain: the state that the run reaches equals the stated boundary. The run
-- has the kernel form of `listV` (`List.rec`), so the buffer value needs an induction.
set_option hygiene false in
macro "fam_e" : tactic => `(tactic| (
  funext φ
  cases rest <;>
  simp [cBL, reH, hEv, hOffA, childF, Queue.Takers.toVal, Queue.listVal, ev, evTryOffered, evTook,
    evTryTook, evSize, evOffered, evOfferStart, scriptIO] <;>
  (clear hb; induction q with
    | nil => rfl
    | cons a' q' ih => exact congrArg (Val.pair a') ih)))

/-- An empty waiter list (`UnsafeUnbounded` with no cell). -/
abbrev T0 : Val := Queue.Takers.toVal {}

/-- The cells of a `BaseBoundedAsyncQueue` at a boundary: contents `q`, no taker, no offerer. -/
abbrev svB (q : List Val) : List Val := [listV q, T0, T0]

/-- The cells of an `UnboundedAsyncQueue` at a boundary: contents `q`, no taker. -/
abbrev svU (q : List Val) : List Val := [listV q, T0]

/-- The heap after `offer` of an `Async` queue: events `offerStart x`, `offered x` (no `Deferred`). -/
def hOffA (h : Heap) (x : Val) : Heap := { h with out := ev evOffered 0 x :: ev evOfferStart 0 x :: h.out }

theorem b_offer_room_aux (o : Nat) (cap : Nat) (hq : DecA o .bounded cap 0)
    (bv : Val) (q : List Val) (hb : unlistV bv = some q) (hn : ((unlistV bv).getD []).length < cap) (x : Val) (rest : List Val) :
    FC (fun _ => True) (cBL o [bv, T0, T0] (Op.toVal (.offer x) :: rest))
      (fun φ => cBL o (svB (q ++ [x])) rest (reH φ (hOffA φ.H x))) := by
  obtain ⟨ho, hc, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBL T0 childF; fsym_run_q 8
  case e => fam_e

theorem d_offer_room_aux (o : Nat) (cap : Nat) (hq : DecA o .dropping cap 0)
    (bv : Val) (q : List Val) (hb : unlistV bv = some q) (hn : ((unlistV bv).getD []).length < cap) (x : Val) (rest : List Val) :
    FC (fun _ => True) (cBL o [bv, T0, T0] (Op.toVal (.offer x) :: rest))
      (fun φ => cBL o (svB (q ++ [x])) rest (reH φ (hOffA φ.H x))) := by
  obtain ⟨ho, hc, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBL T0 childF; fsym_run_q 6
  case e => fam_e

theorem d_offer_full_aux (o : Nat) (cap : Nat) (hq : DecA o .dropping cap 0)
    (bv : Val) (hn : ¬ ((unlistV bv).getD []).length < cap) (x : Val) (rest : List Val) :
    FC (fun _ => True) (cBL o [bv, T0, T0] (Op.toVal (.offer x) :: rest))
      (fun φ => cBL o [bv, T0, T0] rest (reH φ (hOffA φ.H x))) := by
  obtain ⟨ho, hc, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBL T0 childF; fsym_run_q 6
  case e => fam_e

theorem b_tryOffer_room_aux (o : Nat) (k : QueueAsync.BKind) (cap : Nat) (hq : DecA o k cap 0)
    (bv : Val) (q : List Val) (hb : unlistV bv = some q) (hn : ((unlistV bv).getD []).length < cap) (x : Val) (rest : List Val) :
    FC (fun _ => True) (cBL o [bv, T0, T0] (Op.toVal (.tryOffer x) :: rest))
      (fun φ => cBL o (svB (q ++ [x])) rest (reH φ (hEv φ.H (ev evTryOffered 0 (.pair x (.bool true)))))) := by
  obtain ⟨ho, hc, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBL T0 childF; fsym_run_q 5
  case e => fam_e

theorem b_tryOffer_full_aux (o : Nat) (k : QueueAsync.BKind) (cap : Nat) (hq : DecA o k cap 0)
    (bv : Val) (hn : ¬ ((unlistV bv).getD []).length < cap) (x : Val) (rest : List Val) :
    FC (fun _ => True) (cBL o [bv, T0, T0] (Op.toVal (.tryOffer x) :: rest))
      (fun φ => cBL o [bv, T0, T0] rest (reH φ (hEv φ.H (ev evTryOffered 0 (.pair x (.bool false)))))) := by
  obtain ⟨ho, hc, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBL T0 childF; fsym_run_q 5
  case e => fam_e

theorem b_take_some_aux (o : Nat) (k : QueueAsync.BKind) (cap : Nat) (hq : DecA o k cap 0)
    (bv : Val) (a : Val) (q : List Val) (hb : unlistV bv = some (a :: q)) (rest : List Val) :
    FC (fun _ => True) (cBL o [bv, T0, T0] (Op.toVal (.take) :: rest))
      (fun φ => cBL o (svB q) rest (reH φ (hEv φ.H (ev evTook 0 a)))) := by
  obtain ⟨ho, hc, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBL T0 childF; fsym_run_q 7
  case e => fam_e

theorem b_tryTake_some_aux (o : Nat) (k : QueueAsync.BKind) (cap : Nat) (hq : DecA o k cap 0)
    (bv : Val) (a : Val) (q : List Val) (hb : unlistV bv = some (a :: q)) (rest : List Val) :
    FC (fun _ => True) (cBL o [bv, T0, T0] (Op.toVal (.tryTake) :: rest))
      (fun φ => cBL o (svB q) rest (reH φ (hEv φ.H (ev evTryTook 0 (.some a))))) := by
  obtain ⟨ho, hc, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBL T0 childF; fsym_run_q 5
  case e => fam_e

theorem b_tryTake_none_aux (o : Nat) (k : QueueAsync.BKind) (cap : Nat) (hq : DecA o k cap 0)
    (bv : Val) (hb : unlistV bv = some []) (rest : List Val) :
    FC (fun _ => True) (cBL o [bv, T0, T0] (Op.toVal (.tryTake) :: rest))
      (fun φ => cBL o [bv, T0, T0] rest (reH φ (hEv φ.H (ev evTryTook 0 .none)))) := by
  obtain ⟨ho, hc, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBL T0 childF; fsym_run_q 5
  case e => fam_e

theorem b_size_aux (o : Nat) (k : QueueAsync.BKind) (cap : Nat) (hq : DecA o k cap 0)
    (bv : Val) (q : List Val) (hb : unlistV bv = some q) (rest : List Val) :
    FC (fun _ => True) (cBL o [bv, T0, T0] (Op.toVal (.size) :: rest))
      (fun φ => cBL o [bv, T0, T0] rest (reH φ (hEv φ.H (ev evSize 0 (.nat q.length))))) := by
  obtain ⟨ho, hc, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBL T0 childF; fsym_run_q 5
  case e => fam_e

theorem u_offer_aux (o : Nat) (hq : DecU o 0)
    (bv : Val) (q : List Val) (hb : unlistV bv = some q) (x : Val) (rest : List Val) :
    FC (fun _ => True) (cBL o [bv, T0] (Op.toVal (.offer x) :: rest))
      (fun φ => cBL o (svU (q ++ [x])) rest (reH φ (hOffA φ.H x))) := by
  obtain ⟨ho, hc, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBL T0 childF; fsym_run_q 6
  case e => fam_e

theorem u_tryOffer_aux (o : Nat) (hq : DecU o 0)
    (bv : Val) (q : List Val) (hb : unlistV bv = some q) (x : Val) (rest : List Val) :
    FC (fun _ => True) (cBL o [bv, T0] (Op.toVal (.tryOffer x) :: rest))
      (fun φ => cBL o (svU (q ++ [x])) rest (reH φ (hEv φ.H (ev evTryOffered 0 (.pair x (.bool true)))))) := by
  obtain ⟨ho, hc, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBL T0 childF; fsym_run_q 5
  case e => fam_e

theorem u_take_some_aux (o : Nat) (hq : DecU o 0)
    (bv : Val) (a : Val) (q : List Val) (hb : unlistV bv = some (a :: q)) (rest : List Val) :
    FC (fun _ => True) (cBL o [bv, T0] (Op.toVal (.take) :: rest))
      (fun φ => cBL o (svU q) rest (reH φ (hEv φ.H (ev evTook 0 a)))) := by
  obtain ⟨ho, hc, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBL T0 childF; fsym_run_q 7
  case e => fam_e

theorem u_tryTake_some_aux (o : Nat) (hq : DecU o 0)
    (bv : Val) (a : Val) (q : List Val) (hb : unlistV bv = some (a :: q)) (rest : List Val) :
    FC (fun _ => True) (cBL o [bv, T0] (Op.toVal (.tryTake) :: rest))
      (fun φ => cBL o (svU q) rest (reH φ (hEv φ.H (ev evTryTook 0 (.some a))))) := by
  obtain ⟨ho, hc, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBL T0 childF; fsym_run_q 5
  case e => fam_e

theorem u_tryTake_none_aux (o : Nat) (hq : DecU o 0)
    (bv : Val) (hb : unlistV bv = some []) (rest : List Val) :
    FC (fun _ => True) (cBL o [bv, T0] (Op.toVal (.tryTake) :: rest))
      (fun φ => cBL o [bv, T0] rest (reH φ (hEv φ.H (ev evTryTook 0 .none)))) := by
  obtain ⟨ho, hc, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBL T0 childF; fsym_run_q 5
  case e => fam_e

theorem u_size_aux (o : Nat) (hq : DecU o 0)
    (bv : Val) (q : List Val) (hb : unlistV bv = some q) (rest : List Val) :
    FC (fun _ => True) (cBL o [bv, T0] (Op.toVal (.size) :: rest))
      (fun φ => cBL o [bv, T0] rest (reH φ (hEv φ.H (ev evSize 0 (.nat q.length))))) := by
  obtain ⟨ho, hc, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBL T0 childF; fsym_run_q 5
  case e => fam_e

/-! ## Ops that block: `take` on an empty queue, `offer` on a full `BoundedAsyncQueue`

Two parts, cut at the cont cell of the `IOCont` (`F.cont`, `F.async`, `F.asyncCheckAttempt`); no
`Deferred`, no handle. The second part ends suspended in `contGet` (cell `c` waiting). -/

/-- `BaseBoundedAsyncQueue#take` on an empty queue after `IOCont` (cont cell `c`). -/
def bTakeB (o : Nat) (k : QueueAsync.BKind) (cap : Nat) (_hq : DecA o k cap 0) (bv : Val)
    (_hb : unlistV bv = some []) (rest : List Val) (c : Nat) : CFr CounterMask → LS := by
  fsym_state_c (cBL o [bv, T0, T0] (Op.toVal .take :: rest)) 10 c

theorem bTakeA_F (o : Nat) (k : QueueAsync.BKind) (cap : Nat) (hq : DecA o k cap 0) (bv : Val)
    (hb : unlistV bv = some []) (rest : List Val) :
    FC (fun _ => True) (cBL o [bv, T0, T0] (Op.toVal .take :: rest))
      (fun w => bTakeB o k cap hq bv hb rest w.H.conts.length (reH w { w.H with conts := w.H.conts ++ [cellC] })) := by
  unfold cBL T0 childF
  fsym_run_q 10

/-- The suspended end state. -/
def bTakeD (o : Nat) (k : QueueAsync.BKind) (cap : Nat) (_hq : DecA o k cap 0) (bv : Val)
    (_hb : unlistV bv = some []) (rest : List Val) (c : Nat) : CFr CounterMask → LS := by
  fsym_state_pre (bTakeB o k cap _hq bv _hb rest c) 60 (HasCell c)

theorem bTakeB_F (o : Nat) (k : QueueAsync.BKind) (cap : Nat) (hq : DecA o k cap 0) (bv : Val)
    (hb : unlistV bv = some []) (rest : List Val) (c : Nat) :
    FC (HasCell c) (bTakeB o k cap hq bv hb rest c) (bTakeD o k cap hq bv hb rest c) := by
  unfold bTakeB bTakeD
  fsym_run_q 60

/-- `UnboundedAsyncQueue#take` on an empty queue after `IOCont` (cont cell `c`). -/
def uTakeB (o : Nat) (_hq : DecU o 0) (bv : Val) (_hb : unlistV bv = some []) (rest : List Val) (c : Nat) :
    CFr CounterMask → LS := by
  fsym_state_c (cBL o [bv, T0] (Op.toVal .take :: rest)) 10 c

theorem uTakeA_F (o : Nat) (hq : DecU o 0) (bv : Val) (hb : unlistV bv = some []) (rest : List Val) :
    FC (fun _ => True) (cBL o [bv, T0] (Op.toVal .take :: rest))
      (fun w => uTakeB o hq bv hb rest w.H.conts.length (reH w { w.H with conts := w.H.conts ++ [cellC] })) := by
  unfold cBL T0 childF
  fsym_run_q 10

def uTakeD (o : Nat) (_hq : DecU o 0) (bv : Val) (_hb : unlistV bv = some []) (rest : List Val) (c : Nat) :
    CFr CounterMask → LS := by
  fsym_state_pre (uTakeB o _hq bv _hb rest c) 60 (HasCell c)

theorem uTakeB_F (o : Nat) (hq : DecU o 0) (bv : Val) (hb : unlistV bv = some []) (rest : List Val) (c : Nat) :
    FC (HasCell c) (uTakeB o hq bv hb rest c) (uTakeD o hq bv hb rest c) := by
  unfold uTakeB uTakeD
  fsym_run_q 60

/-- `BoundedAsyncQueue#offer` on a full queue after `IOCont` (cont cell `c`). -/
def bOfferB (o : Nat) (cap : Nat) (_hq : DecA o .bounded cap 0) (bv : Val)
    (_hn : ¬ ((unlistV bv).getD []).length < cap) (x : Val) (rest : List Val) (c : Nat) : CFr CounterMask → LS := by
  fsym_state_c (cBL o [bv, T0, T0] (Op.toVal (.offer x) :: rest)) 11 c

theorem bOfferA_F (o : Nat) (cap : Nat) (hq : DecA o .bounded cap 0) (bv : Val)
    (hn : ¬ ((unlistV bv).getD []).length < cap) (x : Val) (rest : List Val) :
    FC (fun _ => True) (cBL o [bv, T0, T0] (Op.toVal (.offer x) :: rest))
      (fun w => bOfferB o cap hq bv hn x rest w.H.conts.length (reH w { w.H with conts := w.H.conts ++ [cellC] })) := by
  unfold cBL T0 childF
  fsym_run_q 11

def bOfferD (o : Nat) (cap : Nat) (_hq : DecA o .bounded cap 0) (bv : Val)
    (_hn : ¬ ((unlistV bv).getD []).length < cap) (x : Val) (rest : List Val) (c : Nat) : CFr CounterMask → LS := by
  fsym_state_pre (bOfferB o cap _hq bv _hn x rest c) 60 (HasCell c)

theorem bOfferB_F (o : Nat) (cap : Nat) (hq : DecA o .bounded cap 0) (bv : Val)
    (hn : ¬ ((unlistV bv).getD []).length < cap) (x : Val) (rest : List Val) (c : Nat) :
    FC (HasCell c) (bOfferB o cap hq bv hn x rest c) (bOfferD o cap hq bv hn x rest c) := by
  unfold bOfferB bOfferD
  fsym_run_q 60

/-! ## The root's drain (`tryTake` until `None`) -/

open CatsEffectInLean.Proofs.Phase8.QueueFam3 (FD reD)
open CatsEffectInLean.Proofs.Phase8.QueueFam2 (rootEnd)
open CatsEffectInLean.Proofs.Phase8.JoinRoot (rootF)

theorem b_dr_some_aux (o : Nat) (k : QueueAsync.BKind) (cap : Nat) (hq : DecA o k cap 0)
    (c : Fiber CounterMask) (bv : Val) (a : Val) (q : List Val) (hb : unlistV bv = some (a :: q)) :
    FD c (fun _ => True) (drL o [bv, T0, T0] c)
      (fun φ => drL o (svB q) c (reD φ { φ.H with out := ev evDrained 0 a :: φ.H.out })) := by
  obtain ⟨ho, hc, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold drL QueueSegs.dr rootF T0; fsym_run_q 1
  case e =>
    funext φ
    unfold drL reD QueueSegs.dr drainIO QueueFactory.tryTakeIO
    rw [hf]
    simp only [QueueAsync.tryTakeIO, ho]
    refine Prod.ext ?_ rfl
    show Exec.mk _ _ _ = Exec.mk _ _ _
    congr 1

theorem b_dr_none_aux (o : Nat) (k : QueueAsync.BKind) (cap : Nat) (hq : DecA o k cap 0)
    (c : Fiber CounterMask) (bv : Val) (hb : unlistV bv = some []) :
    FD c (fun _ => True) (drL o [bv, T0, T0] c)
      (fun φ => rootEnd { φ.H with refs := [bv, T0, T0], trace := .outcomeCb .root (.succeeded .unit) :: φ.H.trace }
        [φ.g, c]) := by
  obtain ⟨ho, hc, hf⟩ := hq
  unfold drL QueueSegs.dr rootF T0 rootEnd QueueSegs.rootDone
  fsym_run_q 40

theorem u_dr_some_aux (o : Nat) (hq : DecU o 0)
    (c : Fiber CounterMask) (bv : Val) (a : Val) (q : List Val) (hb : unlistV bv = some (a :: q)) :
    FD c (fun _ => True) (drL o [bv, T0] c)
      (fun φ => drL o (svU q) c (reD φ { φ.H with out := ev evDrained 0 a :: φ.H.out })) := by
  obtain ⟨ho, hc, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold drL QueueSegs.dr rootF T0; fsym_run_q 1
  case e =>
    funext φ
    unfold drL reD QueueSegs.dr drainIO QueueFactory.tryTakeIO
    rw [hf]
    simp only [QueueAsync.tryTakeIO, ho]
    refine Prod.ext ?_ rfl
    show Exec.mk _ _ _ = Exec.mk _ _ _
    congr 1

theorem u_dr_none_aux (o : Nat) (hq : DecU o 0)
    (c : Fiber CounterMask) (bv : Val) (hb : unlistV bv = some []) :
    FD c (fun _ => True) (drL o [bv, T0] c)
      (fun φ => rootEnd { φ.H with refs := [bv, T0], trace := .outcomeCb .root (.succeeded .unit) :: φ.H.trace }
        [φ.g, c]) := by
  obtain ⟨ho, hc, hf⟩ := hq
  unfold drL QueueSegs.dr rootF T0 rootEnd QueueSegs.rootDone
  fsym_run_q 40

/-! ## The root's start, up to `joinNext` (frame `AFr`) -/

open CatsEffectInLean.Proofs.Phase8.QueueFam3 (FA0)

theorem root_init_bounded_A0 (cap : Nat) (h1 : ¬ cap ≤ 1)
    (hc : (decide (1 < cap) && decide (cap < QueueFactory.asyncLimit)) = true) (s : List Op) :
    FA0 (fun w => QueueSegs.rootStart w.rt w.g (rootIO (.bounded cap) [s] [] (.join [0])))
      (fun w => jStartL (QueueAsync.bObjId .bounded cap 0) w.rt w.g (s.map Op.toVal) (svB [])) := by
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold QueueSegs.rootStart rootIO; fsym_run_q 3
  case e => funext w; cases s <;> rfl

theorem root_init_dropping_A0 (cap : Nat) (h1 : ¬ cap ≤ 1)
    (hc : (decide (1 < cap) && decide (cap < QueueFactory.asyncLimit)) = true) (s : List Op) :
    FA0 (fun w => QueueSegs.rootStart w.rt w.g (rootIO (.dropping cap) [s] [] (.join [0])))
      (fun w => jStartL (QueueAsync.bObjId .dropping cap 0) w.rt w.g (s.map Op.toVal) (svB [])) := by
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold QueueSegs.rootStart rootIO; fsym_run_q 3
  case e => funext w; cases s <;> rfl

theorem root_init_unbounded_A0 (s : List Op) :
    FA0 (fun w => QueueSegs.rootStart w.rt w.g (rootIO .unbounded [s] [] (.join [0])))
      (fun w => jStartL (QueueAsync.uObjId 0) w.rt w.g (s.map Op.toVal) (svU [])) := by
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold QueueSegs.rootStart rootIO; fsym_run_q 3
  case e => funext w; cases s <;> rfl

end CatsEffectInLean.Proofs.Phase8.QueueAsyncFam
