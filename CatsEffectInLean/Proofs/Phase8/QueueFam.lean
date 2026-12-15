import Lean
import CatsEffectInLean.Proofs.Phase8.FamSymRun
import CatsEffectInLean.Proofs.Phase8.QueueSegs

/-!
# Child script ops as family chains (track Q4, batch 8.9)

The ops of `QueueChild.lean`, restated as family chains (`FamChain.FChain`) over the child frame
`CFr`: every middle state of the op is a family that is transparent (`TrC`). So when the root
runs between two steps of the child and changes the shared fields (resume tag, callbacks of
the child entry, fiber table, heap fields other than `refs`, `out`, `deferreds`), the child is
still at a position of the same chain (review batch 28, N4: the fixed parts of each segment are
the child-owned fields; all other fields are free).

The blocking ops allocate a cont cell (`ioCont`, index `conts.length`) and a callback handle
(`deferredReg`, index `handles`). A state that stores `conts.length` or `handles` is not
transparent: the root can allocate too. The chain is cut there; the next part takes the index as
a free parameter (`c`, `hd`) and the precondition `H.conts[c]? = some cellC`.

The root chains `jpB_F` and `jpC_F` at the end of this file are superseded (review batch 30,
N4): they run the root over several steps, but the coupling proof (`QueueConcCore.lean`, track Q6)
must take the root one step at a time. It uses the Q5 cuts `jp3_jp4_F`, `jp4_jp5_F`,
`jp5_jp7_F` and `jp7_jp8_F` (`QueueFam2.lean`) and the `MStep` facts of `QueueFam3.lean`.
-/

namespace CatsEffectInLean.Proofs.Phase8.QueueFam

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Proofs.Phase8.MChain CatsEffectInLean.Proofs.Phase8.MSymRun
open CatsEffectInLean.Proofs.Phase8.SeqEnv CatsEffectInLean.Proofs.Phase8.QueueChild
open CatsEffectInLean.Proofs.Phase8.FamChain CatsEffectInLean.Proofs.Phase8.FamSymRun
open CatsEffectInLean.Std
open CatsEffectInLean.Proofs.Phase8.QueueDec (DecQ)

set_option autoImplicit false
set_option maxRecDepth 20000

abbrev LS := CatsEffectInLean.Proofs.Phase8.SingleFiber.LState CounterMask

/-- The child at a script boundary with the queue state value `sv` in cell 0. -/
def cBV (o : Nat) (sv : Val) (s : List Val) : CFr CounterMask → LS :=
  fun φ => ({ fib := childF φ.rt φ.cbs, heap := { φ.H with refs := [sv] }, fibers := φ.fs }, scriptIO o 0 s)

/-- The child at a script boundary with contents `q` and size field `n`. -/
abbrev cBF (o : Nat) (q : List Val) (n : Nat) (s : List Val) : CFr CounterMask → LS :=
  cBV o (stQ q n) s

/-- The frame with a new heap. -/
def reH (φ : CFr CounterMask) (H : Heap) : CFr CounterMask := ⟨φ.rt, φ.cbs, φ.fs, H⟩

/-- The new cont cell of a blocking op, before `contGet`. -/
def cellC : ContState := { fiber := 1, wasFinalizing := false }

/-- The precondition after the cont cell allocation. -/
def HasCell (c : Nat) (w : CFr CounterMask) : Prop := w.H.conts[c]? = some cellC

abbrev FC (P : CFr CounterMask → Prop) := FChain {} counterMaskModel (envOfG qG) TrC P

/-! ## Ops that do not block -/

theorem offer_room_F (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : DecQ o k cap 0)
    (q : List Val) (n : Nat) (hn : n < cap) (x : Val) (rest : List Val) :
    FC (fun _ => True) (cBF o q n (Op.toVal (.offer x) :: rest))
      (fun φ => cBF o (q ++ [x]) (n + 1) rest (reH φ (hOff φ.H x))) := by
  obtain ⟨ho, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBF cBV childF stQ; fsym_run_q 9
  case e => funext φ; cases rest <;> rfl

theorem tryOffer_room_F (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : DecQ o k cap 0)
    (q : List Val) (n : Nat) (hn : n < cap) (x : Val) (rest : List Val) :
    FC (fun _ => True) (cBF o q n (Op.toVal (.tryOffer x) :: rest))
      (fun φ => cBF o (q ++ [x]) (n + 1) rest (reH φ (hEv φ.H (ev evTryOffered 0 (.pair x (.bool true)))))) := by
  obtain ⟨ho, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBF cBV childF stQ; fsym_run_q 7
  case e => funext φ; cases rest <;> rfl

theorem tryOffer_full_bounded_F (o : Nat) (cap : Nat) (hq : DecQ o .bounded cap 0)
    (q : List Val) (n : Nat) (hn : ¬ n < cap) (x : Val) (rest : List Val) :
    FC (fun _ => True) (cBF o q n (Op.toVal (.tryOffer x) :: rest))
      (fun φ => cBF o q n rest (reH φ (hEv φ.H (ev evTryOffered 0 (.pair x (.bool false)))))) := by
  obtain ⟨ho, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBF cBV childF stQ; fsym_run_q 7
  case e => funext φ; cases rest <;> rfl

theorem take_some_aux_F (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : DecQ o k cap 0)
    (a : Val) (q : List Val) (m : Nat) (sv : Val)
    (hs : QueueConcurrent.St.ofVal? sv = some { queue := a :: q, size := m + 1, takers := [], offerers := [] })
    (rest : List Val) :
    FC (fun _ => True) (cBV o sv (Op.toVal .take :: rest))
      (fun φ => cBF o q m rest (reH φ (hEvD φ.H (ev evTook 0 a)))) := by
  obtain ⟨ho, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBV childF; fsym_run_q 8
  case e => funext φ; cases rest <;> rfl

theorem take_some_F (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : DecQ o k cap 0)
    (a : Val) (q : List Val) (m : Nat) (rest : List Val) :
    FC (fun _ => True) (cBF o (a :: q) (m + 1) (Op.toVal .take :: rest))
      (fun φ => cBF o q m rest (reH φ (hEvD φ.H (ev evTook 0 a)))) :=
  take_some_aux_F o k cap hq a q m _ (st_ofVal_stQ (a :: q) (m + 1)) rest

theorem tryTake_some_aux_F (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : DecQ o k cap 0)
    (a : Val) (q : List Val) (m : Nat) (sv : Val)
    (hs : QueueConcurrent.St.ofVal? sv = some { queue := a :: q, size := m + 1, takers := [], offerers := [] })
    (rest : List Val) :
    FC (fun _ => True) (cBV o sv (Op.toVal .tryTake :: rest))
      (fun φ => cBF o q m rest (reH φ (hEv φ.H (ev evTryTook 0 (.some a))))) := by
  obtain ⟨ho, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBV childF; fsym_run_q 7
  case e => funext φ; cases rest <;> rfl

theorem tryTake_some_F (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : DecQ o k cap 0)
    (a : Val) (q : List Val) (m : Nat) (rest : List Val) :
    FC (fun _ => True) (cBF o (a :: q) (m + 1) (Op.toVal .tryTake :: rest))
      (fun φ => cBF o q m rest (reH φ (hEv φ.H (ev evTryTook 0 (.some a))))) :=
  tryTake_some_aux_F o k cap hq a q m _ (st_ofVal_stQ (a :: q) (m + 1)) rest

theorem tryTake_none_F (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : DecQ o k cap 0)
    (n : Nat) (rest : List Val) :
    FC (fun _ => True) (cBF o [] n (Op.toVal .tryTake :: rest))
      (fun φ => cBF o [] n rest (reH φ (hEv φ.H (ev evTryTook 0 .none)))) := by
  obtain ⟨ho, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBF cBV childF stQ; fsym_run_q 7
  case e => funext φ; cases rest <;> rfl

theorem size_F (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : DecQ o k cap 0)
    (q : List Val) (n : Nat) (rest : List Val) :
    FC (fun _ => True) (cBF o q n (Op.toVal .size :: rest))
      (fun φ => cBF o q n rest (reH φ (hEv φ.H (ev evSize 0 (.nat n))))) := by
  obtain ⟨ho, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBF cBV childF stQ; fsym_run_q 5
  case e => funext φ; cases rest <;> rfl

theorem offer_full_dropping_F (o : Nat) (cap : Nat) (hq : DecQ o .dropping cap 0)
    (q : List Val) (n : Nat) (hn : ¬ n < cap) (x : Val) (rest : List Val) :
    FC (fun _ => True) (cBF o q n (Op.toVal (.offer x) :: rest))
      (fun φ => cBF o q n rest (reH φ (hOff φ.H x))) := by
  obtain ⟨ho, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBF cBV childF stQ; fsym_run_q 9
  case e => funext φ; cases rest <;> rfl

theorem tryOffer_full_dropping_F (o : Nat) (cap : Nat) (hq : DecQ o .dropping cap 0)
    (q : List Val) (n : Nat) (hn : ¬ n < cap) (x : Val) (rest : List Val) :
    FC (fun _ => True) (cBF o q n (Op.toVal (.tryOffer x) :: rest))
      (fun φ => cBF o q n rest (reH φ (hEv φ.H (ev evTryOffered 0 (.pair x (.bool false)))))) := by
  obtain ⟨ho, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBF cBV childF stQ; fsym_run_q 7
  case e => funext φ; cases rest <;> rfl

theorem offer_full_circular_aux_F (o : Nat) (cap : Nat) (hq : DecQ o .circular cap 0)
    (a : Val) (q : List Val) (n : Nat) (hn : ¬ n < cap) (sv : Val)
    (hs : QueueConcurrent.St.ofVal? sv = some { queue := a :: q, size := n, takers := [], offerers := [] })
    (x : Val) (rest : List Val) :
    FC (fun _ => True) (cBV o sv (Op.toVal (.offer x) :: rest))
      (fun φ => cBF o (q ++ [x]) n rest (reH φ (hOff φ.H x))) := by
  obtain ⟨ho, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBV childF; fsym_run_q 9
  case e => funext φ; cases rest <;> rfl

theorem offer_full_circular_F (o : Nat) (cap : Nat) (hq : DecQ o .circular cap 0)
    (a : Val) (q : List Val) (n : Nat) (hn : ¬ n < cap) (x : Val) (rest : List Val) :
    FC (fun _ => True) (cBF o (a :: q) n (Op.toVal (.offer x) :: rest))
      (fun φ => cBF o (q ++ [x]) n rest (reH φ (hOff φ.H x))) :=
  offer_full_circular_aux_F o cap hq a q n hn _ (st_ofVal_stQ (a :: q) n) x rest

theorem tryOffer_full_circular_aux_F (o : Nat) (cap : Nat) (hq : DecQ o .circular cap 0)
    (a : Val) (q : List Val) (n : Nat) (hn : ¬ n < cap) (sv : Val)
    (hs : QueueConcurrent.St.ofVal? sv = some { queue := a :: q, size := n, takers := [], offerers := [] })
    (x : Val) (rest : List Val) :
    FC (fun _ => True) (cBV o sv (Op.toVal (.tryOffer x) :: rest))
      (fun φ => cBF o (q ++ [x]) n rest (reH φ (hEv φ.H (ev evTryOffered 0 (.pair x (.bool true)))))) := by
  obtain ⟨ho, hf⟩ := hq
  refine FChain.of_eq (T := ?T) ?c ?e
  case c => unfold cBV childF; fsym_run_q 7
  case e => funext φ; cases rest <;> rfl

theorem tryOffer_full_circular_F (o : Nat) (cap : Nat) (hq : DecQ o .circular cap 0)
    (a : Val) (q : List Val) (n : Nat) (hn : ¬ n < cap) (x : Val) (rest : List Val) :
    FC (fun _ => True) (cBF o (a :: q) n (Op.toVal (.tryOffer x) :: rest))
      (fun φ => cBF o (q ++ [x]) n rest (reH φ (hEv φ.H (ev evTryOffered 0 (.pair x (.bool true)))))) :=
  tryOffer_full_circular_aux_F o cap hq a q n hn _ (st_ofVal_stQ (a :: q) n) x rest

/-! ## `take` on an empty queue: three parts, cut at the two allocations -/

/-- After `ioCont` (cont cell `c`). -/
def takeB (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (_hq : DecQ o k cap 0) (n : Nat)
    (rest : List Val) (c : Nat) : CFr CounterMask → LS := by
  fsym_state_c (cBF o [] n (Op.toVal .take :: rest)) 12 c

theorem takeA_F (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : DecQ o k cap 0)
    (n : Nat) (rest : List Val) :
    FC (fun _ => True) (cBF o [] n (Op.toVal .take :: rest))
      (fun w => takeB o k cap hq n rest w.H.conts.length (reH w { w.H with conts := w.H.conts ++ [cellC] })) := by
  unfold cBF cBV childF stQ
  fsym_run_q 12

/-- After `deferredReg` (handle `hd`). -/
def takeC (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (_hq : DecQ o k cap 0) (n : Nat)
    (rest : List Val) (c hd : Nat) : CFr CounterMask → LS := by
  fsym_state_h (takeB o k cap _hq n rest c) 2 hd

theorem takeB_F (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : DecQ o k cap 0)
    (n : Nat) (rest : List Val) (c : Nat) :
    FC (HasCell c) (takeB o k cap hq n rest c)
      (fun w => takeC o k cap hq n rest c w.H.handles (reH w { w.H with handles := w.H.handles + 1 })) := by
  unfold takeB takeC
  fsym_run_q 2

/-- The suspended end state. -/
def takeD (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (_hq : DecQ o k cap 0) (n : Nat)
    (rest : List Val) (c hd : Nat) : CFr CounterMask → LS := by
  fsym_state_pre (takeC o k cap _hq n rest c hd) 60 (HasCell c)

theorem takeC_F (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : DecQ o k cap 0)
    (n : Nat) (rest : List Val) (c hd : Nat) :
    FC (HasCell c) (takeC o k cap hq n rest c hd) (takeD o k cap hq n rest c hd) := by
  unfold takeC takeD
  fsym_run_q 60

/-! ## `offer x` on a full bounded queue: three parts, cut at the two allocations -/

/-- After `ioCont` (cont cell `c`). -/
def offerB (o : Nat) (cap : Nat) (_hq : DecQ o .bounded cap 0) (q : List Val) (n : Nat)
    (_hn : ¬ n < cap) (x : Val) (rest : List Val) (c : Nat) : CFr CounterMask → LS := by
  fsym_state_c (cBF o q n (Op.toVal (.offer x) :: rest)) 13 c

theorem offerA_F (o : Nat) (cap : Nat) (hq : DecQ o .bounded cap 0) (q : List Val) (n : Nat)
    (hn : ¬ n < cap) (x : Val) (rest : List Val) :
    FC (fun _ => True) (cBF o q n (Op.toVal (.offer x) :: rest))
      (fun w => offerB o cap hq q n hn x rest w.H.conts.length
        (reH w { w.H with conts := w.H.conts ++ [cellC] })) := by
  obtain ⟨ho, hf⟩ := hq
  unfold cBF cBV childF stQ
  fsym_run_q 13

/-- After `deferredReg` (handle `hd`). -/
def offerC (o : Nat) (cap : Nat) (_hq : DecQ o .bounded cap 0) (q : List Val) (n : Nat)
    (_hn : ¬ n < cap) (x : Val) (rest : List Val) (c hd : Nat) : CFr CounterMask → LS := by
  fsym_state_h (offerB o cap _hq q n _hn x rest c) 2 hd

theorem offerB_F (o : Nat) (cap : Nat) (hq : DecQ o .bounded cap 0) (q : List Val) (n : Nat)
    (hn : ¬ n < cap) (x : Val) (rest : List Val) (c : Nat) :
    FC (HasCell c) (offerB o cap hq q n hn x rest c)
      (fun w => offerC o cap hq q n hn x rest c w.H.handles
        (reH w { w.H with handles := w.H.handles + 1 })) := by
  unfold offerB offerC
  fsym_run_q 2

/-- The suspended end state. -/
def offerD (o : Nat) (cap : Nat) (_hq : DecQ o .bounded cap 0) (q : List Val) (n : Nat)
    (_hn : ¬ n < cap) (x : Val) (rest : List Val) (c hd : Nat) : CFr CounterMask → LS := by
  fsym_state_pre (offerC o cap _hq q n _hn x rest c hd) 60 (HasCell c)

theorem offerC_F (o : Nat) (cap : Nat) (hq : DecQ o .bounded cap 0) (q : List Val) (n : Nat)
    (hn : ¬ n < cap) (x : Val) (rest : List Val) (c hd : Nat) :
    FC (HasCell c) (offerC o cap hq q n hn x rest c hd) (offerD o cap hq q n hn x rest c hd) := by
  unfold offerC offerD
  fsym_run_q 60

/-! ## The root join protocol as family chains over the root frame `RFr`

The positions `QueueSegs.jp1` .. `jp8` take the fiber table `[w.g, w.c]` from the frame: the
child changes its own entry and the heap between two root steps. Cuts: the cont cell (`jp3`,
index `ci`) and the handle (`jp5`, index `hd`); `joinReg` also pushes the join callback on the
child entry, a change of the frame. -/

open CatsEffectInLean.Proofs.Phase8.QueueSegs (jp1 jp2 jp3 jp4 jp5 jp6 jp7 jp8 cell0)

abbrev FR (P : RFr CounterMask → Prop) := FChain {} counterMaskModel (envOfG qG) TrR P

theorem jpA_F (o : Nat) :
    FR (fun _ => True) (fun w => jp1 o w.rt w.H [w.g, w.c])
      (fun w => jp3 o w.rt { w.H with conts := w.H.conts ++ [QueueSegs.cell0] } [w.g, w.c] w.H.conts.length) := by
  unfold jp1 jp3 QueueSegs.cell0 JoinRoot.rootF QueueSegs.osJ
  fsym_run 2

/-- The frame after `joinReg`: one more handle, the join callback on the child entry (whose
outcome is `none`, the precondition of the step). -/
def regR (w : RFr CounterMask) (ci : Nat) : RFr CounterMask :=
  ⟨w.rt, w.g, { w.c with outcome := none, callbacks := (w.H.handles, .join ci) :: w.c.callbacks },
    { w.H with handles := w.H.handles + 1 }⟩

/-- Superseded (review batch 30, N4): the coupling uses the Q5 cuts `jp3_jp4_F`, `jp4_jp5_F`. -/
theorem jpB_F (o : Nat) (ci : Nat) :
    FR (fun w => w.c.outcome = none) (fun w => jp3 o w.rt w.H [w.g, w.c] ci)
      (fun w => jp5 o (regR w ci).rt (regR w ci).H [(regR w ci).g, (regR w ci).c] ci w.H.handles) := by
  unfold jp3 jp5 regR QueueSegs.rootUnc JoinRoot.rootF QueueSegs.osJ
  fsym_run 3

/-- Superseded (review batch 30, N4): the coupling uses the Q5 cuts `jp5_jp7_F`, `jp7_jp8_F`. -/
theorem jpC_F (o : Nat) (ci hd : Nat) :
    FR (fun w => w.H.conts[ci]? = some QueueSegs.cell0) (fun w => jp5 o w.rt w.H [w.g, w.c] ci hd)
      (fun w => jp8 o w.rt w.H [w.g, w.c] ci hd) := by
  unfold jp5 jp8 QueueSegs.cell0 QueueSegs.rootUnc JoinRoot.rootF QueueSegs.osJ QueueSegs.rootWaitG
    QueueSegs.cellWait
  fsym_run 6

end CatsEffectInLean.Proofs.Phase8.QueueFam
