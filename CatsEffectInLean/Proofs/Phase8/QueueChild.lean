import Lean
import CatsEffectInLean.Proofs.Phase8.MSymRun
import CatsEffectInLean.Proofs.Phase8.QueueDec

/-!
# Child side of the Queue harness: script segments with a free capacity (track Q2, batch 8.7)

The child fiber of the Queue harness (`Props/Phase7/Queue.lean`, `scriptIO o 0 s`) runs one
script op after the other. This module proves the run of single ops as `MChain`s of `MStep`s
(`MChain.lean`) with a free frame: any resume tag `rt`, any callback list `cbs` (the root adds
its join callback), any fiber table `fs`, any heap `h` except `refs`. The queue object is a
free id `o` with the decoder equations `Obj.ofId? o = some (.abs k cap 0)` and
`famOf o = some .abs` as hypotheses (`QueueDec.DecQ`); `QueueDec.decQ_objId` proves them for
the real object `objId k cap 0` for every `k`, `cap`. The capacity `cap` and the queue contents
`q` are free; a branch of the mirror is selected by a hypothesis (`n < cap` or its negation).

Why the free id: with `o = objId k cap 0` and a free `cap`, the kernel cannot evaluate
`Obj.ofId?` and unfolds the pairing arithmetic of `valToNat` (track Q continuation: 33 GB).
With a free `o` and the two equations, `msym_run` rewrites each decoder call (3 s, 1.7 GB).

`msym_run_q`: `msym_run` with one more `simp` lemma (`unlistV_pair_listV`): the run reads the
queue state `St.ofVal?`, and the kernel has already unfolded `listV (a :: q)` to
`pair a (listV q)`.

Not here: the end of the script (the child's `done` runs the join callback), `cede` (a yield,
`MultiFiber.goodRes_of_mCStep`), the coupling invariant and the `MultiFiber.Spec` instance
(see the registry note of `std.Queue.Concurrent.seqSpec`).
-/

namespace CatsEffectInLean.Proofs.Phase8.QueueChild

open Lean Elab Tactic
open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Proofs.Phase8.MChain CatsEffectInLean.Proofs.Phase8.MSymRun
open CatsEffectInLean.Proofs.Phase8.SymRun
open CatsEffectInLean.Proofs.Phase8.SeqEnv
open CatsEffectInLean.Std

theorem unlistV_pair_listV (a : Val) (l : List Val) : unlistV (.pair a (listV l)) = some (a :: l) := by
  simp [unlistV, unlistV_listV]

/-- `queueProfile` with `unlistV_pair_listV`. -/
def queueProfileQ : Profile :=
  { queueProfile with simpExtra := [``CatsEffectInLean.Model.Codec.unlistV_listV, ``unlistV_pair_listV] }

/-- `msym_run_q n`: `msym_run n` with the profile `queueProfileQ`. -/
elab "msym_run_q" n:num : tactic => msymRunWith queueProfileQ n.getNat

/-- The child fiber entry at a script boundary (resume tag and callbacks free). -/
def childF (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) : Fiber CounterMask :=
  { id := 1, callbacks := cbs, resumeTag := rt, resumeIO := none, conts := [.runTerminusK], mask := {} }

/-- The `AbstractQueue` state value with contents `q`, size field `n`, no takers, no offerers. -/
def stQ (q : List Val) (n : Nat) : Val :=
  QueueConcurrent.St.toVal { queue := q, size := n, takers := [], offerers := [] }

/-- The child at a script boundary: the queue state is the only `Ref` (cell 0). -/
def cB (o : Nat) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask))
    (h : Heap) (q : List Val) (n : Nat) (s : List Val) : SingleFiber.LState CounterMask :=
  ({ fib := childF rt cbs, heap := { h with refs := [stQ q n] }, fibers := fs }, scriptIO o 0 s)

/-- The heap after an op with one event `e` (no new `Deferred` cell). -/
def hEv (h : Heap) (e : Val) : Heap := { h with out := e :: h.out }

/-- The heap after an op with one event `e` and one new `Deferred` cell. -/
def hEvD (h : Heap) (e : Val) : Heap := { h with out := e :: h.out, deferreds := h.deferreds ++ [{}] }

/-- The heap after `offer`: events `offerStart x`, then `offered x`; one new `Deferred` cell. -/
def hOff (h : Heap) (x : Val) : Heap :=
  { h with out := ev evOffered 0 x :: ev evOfferStart 0 x :: h.out, deferreds := h.deferreds ++ [{}] }

theorem st_ofVal_stQ (q : List Val) (n : Nat) :
    QueueConcurrent.St.ofVal? (stQ q n) = some { queue := q, size := n, takers := [], offerers := [] } := by
  simp [stQ, QueueConcurrent.St.toVal, QueueConcurrent.St.ofVal?, QueueConcurrent.defIds, unlistV_listV, listV, unlistV]

/-- A chain to the normal form `T` of the run is a chain to any `t` equal to it (the target
`scriptIO o 0 rest` does not normalize to the kernel form `List.rec ...` of the run). -/
theorem chain_eq {s T t : SingleFiber.LState CounterMask}
    (h : MChain {} counterMaskModel (envOfG qG) s T) (e : T = t) :
    MChain {} counterMaskModel (envOfG qG) s t := e ▸ h

set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-! ## The probe of review batch 26 (committed), and the same with a free capacity -/

/-- Child `offer x` on `boundedForConcurrent(1)` (the real object id), empty queue: 9 steps;
events `offerStart`, `offered`; contents `[x]`; one new `Deferred` cell (`Q:398`). -/
theorem probe_offer_cap1 (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (g c : Fiber CounterMask)
    (h : Heap) (x : Val) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG)
      (cB (QueueConcurrent.objId .bounded 1 0) rt cbs [g, c] h [] 0 (Op.toVal (.offer x) :: rest))
      (cB (QueueConcurrent.objId .bounded 1 0) rt cbs [g, c]
        (hOff h x) [x] 1 rest) := by
  refine chain_eq (T := ?T) ?c ?e
  case c =>
    simp only [cB, childF, stQ, hOff, hEv, hEvD, ev, evOffered, evOfferStart]
    msym_run_q 9
  case e => cases rest <;> rfl

/-- `offer x` with room (`n < cap`), any kind, any capacity, any contents (free object id with
its decoder equations). -/
theorem offer_room (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : QueueDec.DecQ o k cap 0)
    (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask)) (h : Heap)
    (q : List Val) (n : Nat) (hn : n < cap) (x : Val) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG)
      (cB o rt cbs fs h q n (Op.toVal (.offer x) :: rest))
      (cB o rt cbs fs (hOff h x) (q ++ [x]) (n + 1) rest) := by
  obtain ⟨ho, hf⟩ := hq
  refine chain_eq (T := ?T) ?c ?e
  case c =>
    simp only [cB, childF, stQ, hOff, hEv, hEvD, ev, evOffered, evOfferStart]
    msym_run_q 9
  case e => cases rest <;> rfl

/-- The free-capacity probe: `offer x` on `boundedForConcurrent(cap)` (the real object id) with
`0 < cap`, empty queue. -/
theorem probe_offer_cap (cap : Nat) (hc : 0 < cap) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb))
    (g c : Fiber CounterMask) (h : Heap) (x : Val) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG)
      (cB (QueueConcurrent.objId .bounded cap 0) rt cbs [g, c] h [] 0 (Op.toVal (.offer x) :: rest))
      (cB (QueueConcurrent.objId .bounded cap 0) rt cbs [g, c]
        (hOff h x) [x] 1 rest) :=
  offer_room _ .bounded cap (QueueDec.decQ_objId .bounded cap 0) rt cbs [g, c] h [] 0 hc x rest

/-! ## More ops with room or with elements -/

/-- `tryOffer x` with room: `tryOffered (x, true)`. -/
theorem tryOffer_room (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : QueueDec.DecQ o k cap 0)
    (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask)) (h : Heap)
    (q : List Val) (n : Nat) (hn : n < cap) (x : Val) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG)
      (cB o rt cbs fs h q n (Op.toVal (.tryOffer x) :: rest))
      (cB o rt cbs fs (hEv h (ev evTryOffered 0 (.pair x (.bool true)))) (q ++ [x]) (n + 1) rest) := by
  obtain ⟨ho, hf⟩ := hq
  refine chain_eq (T := ?T) ?c ?e
  case c =>
    simp only [cB, childF, stQ, hOff, hEv, hEvD, ev, evTryOffered]
    msym_run_q 7
  case e => cases rest <;> rfl

/-- `tryOffer x` on a full bounded queue: `tryOffered (x, false)`, contents unchanged. -/
theorem tryOffer_full_bounded (o : Nat) (cap : Nat) (hq : QueueDec.DecQ o .bounded cap 0)
    (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask)) (h : Heap)
    (q : List Val) (n : Nat) (hn : ¬ n < cap) (x : Val) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG)
      (cB o rt cbs fs h q n (Op.toVal (.tryOffer x) :: rest))
      (cB o rt cbs fs (hEv h (ev evTryOffered 0 (.pair x (.bool false)))) q n rest) := by
  obtain ⟨ho, hf⟩ := hq
  refine chain_eq (T := ?T) ?c ?e
  case c =>
    simp only [cB, childF, stQ, hOff, hEv, hEvD, ev, evTryOffered]
    msym_run_q 7
  case e => cases rest <;> rfl

/-- Helper: the state cell holds a free value `sv` that decodes to contents `a :: q` (the
kernel unfolds `unlistV (listV (a :: q))` by structural recursion before a `simp` lemma can
match; a decoder equation on a free value avoids it). -/
theorem take_some_aux (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : QueueDec.DecQ o k cap 0)
    (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask)) (h : Heap)
    (a : Val) (q : List Val) (m : Nat) (sv : Val)
    (hs : QueueConcurrent.St.ofVal? sv = some { queue := a :: q, size := m + 1, takers := [], offerers := [] })
    (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG)
      ({ fib := childF rt cbs, heap := { h with refs := [sv] }, fibers := fs }, scriptIO o 0 (Op.toVal .take :: rest))
      (cB o rt cbs fs (hEvD h (ev evTook 0 a)) q m rest) := by
  obtain ⟨ho, hf⟩ := hq
  refine chain_eq (T := ?T) ?c ?e
  case c =>
    simp only [cB, childF, stQ, hOff, hEv, hEvD, ev, evTook]
    msym_run_q 8
  case e => cases rest <;> rfl

/-- `take` on a queue with head `a`: `took a`. -/
theorem take_some (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : QueueDec.DecQ o k cap 0)
    (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask)) (h : Heap)
    (a : Val) (q : List Val) (m : Nat) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG)
      (cB o rt cbs fs h (a :: q) (m + 1) (Op.toVal .take :: rest))
      (cB o rt cbs fs (hEvD h (ev evTook 0 a)) q m rest) :=
  take_some_aux o k cap hq rt cbs fs h a q m _ (st_ofVal_stQ (a :: q) (m + 1)) rest

/-- Helper: the state cell holds a free value `sv` that decodes to contents `a :: q` (the
kernel unfolds `unlistV (listV (a :: q))` by structural recursion before a `simp` lemma can
match; a decoder equation on a free value avoids it). -/
theorem tryTake_some_aux (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : QueueDec.DecQ o k cap 0)
    (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask)) (h : Heap)
    (a : Val) (q : List Val) (m : Nat) (sv : Val)
    (hs : QueueConcurrent.St.ofVal? sv = some { queue := a :: q, size := m + 1, takers := [], offerers := [] })
    (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG)
      ({ fib := childF rt cbs, heap := { h with refs := [sv] }, fibers := fs }, scriptIO o 0 (Op.toVal .tryTake :: rest))
      (cB o rt cbs fs (hEv h (ev evTryTook 0 (.some a))) q m rest) := by
  obtain ⟨ho, hf⟩ := hq
  refine chain_eq (T := ?T) ?c ?e
  case c =>
    simp only [cB, childF, stQ, hOff, hEv, hEvD, ev, evTryTook]
    msym_run_q 7
  case e => cases rest <;> rfl

/-- `tryTake` on a queue with head `a`: `tryTook (some a)`. -/
theorem tryTake_some (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : QueueDec.DecQ o k cap 0)
    (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask)) (h : Heap)
    (a : Val) (q : List Val) (m : Nat) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG)
      (cB o rt cbs fs h (a :: q) (m + 1) (Op.toVal .tryTake :: rest))
      (cB o rt cbs fs (hEv h (ev evTryTook 0 (.some a))) q m rest) :=
  tryTake_some_aux o k cap hq rt cbs fs h a q m _ (st_ofVal_stQ (a :: q) (m + 1)) rest

/-- `tryTake` on an empty queue: `tryTook none`. -/
theorem tryTake_none (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : QueueDec.DecQ o k cap 0)
    (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask)) (h : Heap)
    (n : Nat) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG)
      (cB o rt cbs fs h [] n (Op.toVal .tryTake :: rest))
      (cB o rt cbs fs (hEv h (ev evTryTook 0 .none)) [] n rest) := by
  obtain ⟨ho, hf⟩ := hq
  refine chain_eq (T := ?T) ?c ?e
  case c =>
    simp only [cB, childF, stQ, hOff, hEv, hEvD, ev, evTryTook]
    msym_run_q 7
  case e => cases rest <;> rfl

/-- `size`: `size n`. -/
theorem size_op (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : QueueDec.DecQ o k cap 0)
    (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask)) (h : Heap)
    (q : List Val) (n : Nat) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG)
      (cB o rt cbs fs h q n (Op.toVal .size :: rest))
      (cB o rt cbs fs (hEv h (ev evSize 0 (.nat n))) q n rest) := by
  obtain ⟨ho, hf⟩ := hq
  refine chain_eq (T := ?T) ?c ?e
  case c =>
    simp only [cB, childF, stQ, hOff, hEv, hEvD, ev, evSize]
    msym_run_q 5
  case e => cases rest <;> rfl

/-- `offer x` on a full dropping queue (`Q:556`): `offered x`, contents unchanged. -/
theorem offer_full_dropping (o : Nat) (cap : Nat) (hq : QueueDec.DecQ o .dropping cap 0)
    (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask)) (h : Heap)
    (q : List Val) (n : Nat) (hn : ¬ n < cap) (x : Val) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG)
      (cB o rt cbs fs h q n (Op.toVal (.offer x) :: rest))
      (cB o rt cbs fs (hOff h x) q n rest) := by
  obtain ⟨ho, hf⟩ := hq
  refine chain_eq (T := ?T) ?c ?e
  case c =>
    simp only [cB, childF, stQ, hOff, hEv, hEvD, ev, evOffered, evOfferStart]
    msym_run_q 9
  case e => cases rest <;> rfl

/-- `tryOffer x` on a full dropping queue: `tryOffered (x, false)`, contents unchanged. -/
theorem tryOffer_full_dropping (o : Nat) (cap : Nat) (hq : QueueDec.DecQ o .dropping cap 0)
    (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask)) (h : Heap)
    (q : List Val) (n : Nat) (hn : ¬ n < cap) (x : Val) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG)
      (cB o rt cbs fs h q n (Op.toVal (.tryOffer x) :: rest))
      (cB o rt cbs fs (hEv h (ev evTryOffered 0 (.pair x (.bool false)))) q n rest) := by
  obtain ⟨ho, hf⟩ := hq
  refine chain_eq (T := ?T) ?c ?e
  case c =>
    simp only [cB, childF, stQ, hOff, hEv, hEvD, ev, evTryOffered]
    msym_run_q 7
  case e => cases rest <;> rfl

/-- Helper for `offer_full_circular` (decoded state value, as `take_some_aux`). -/
theorem offer_full_circular_aux (o : Nat) (cap : Nat) (hq : QueueDec.DecQ o .circular cap 0)
    (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask)) (h : Heap)
    (a : Val) (q : List Val) (n : Nat) (hn : ¬ n < cap) (sv : Val)
    (hs : QueueConcurrent.St.ofVal? sv = some { queue := a :: q, size := n, takers := [], offerers := [] })
    (x : Val) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG)
      ({ fib := childF rt cbs, heap := { h with refs := [sv] }, fibers := fs }, scriptIO o 0 (Op.toVal (.offer x) :: rest))
      (cB o rt cbs fs (hOff h x) (q ++ [x]) n rest) := by
  obtain ⟨ho, hf⟩ := hq
  refine chain_eq (T := ?T) ?c ?e
  case c =>
    simp only [cB, childF, stQ, hOff, hEv, hEvD, ev, evOffered, evOfferStart]
    msym_run_q 9
  case e => cases rest <;> rfl

/-- `offer x` on a full circular buffer (`Q:566-575`): the head is dropped, `x` appended. -/
theorem offer_full_circular (o : Nat) (cap : Nat) (hq : QueueDec.DecQ o .circular cap 0)
    (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask)) (h : Heap)
    (a : Val) (q : List Val) (n : Nat) (hn : ¬ n < cap) (x : Val) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG)
      (cB o rt cbs fs h (a :: q) n (Op.toVal (.offer x) :: rest))
      (cB o rt cbs fs (hOff h x) (q ++ [x]) n rest) :=
  offer_full_circular_aux o cap hq rt cbs fs h a q n hn _ (st_ofVal_stQ (a :: q) n) x rest

/-- Helper for `tryOffer_full_circular`. -/
theorem tryOffer_full_circular_aux (o : Nat) (cap : Nat) (hq : QueueDec.DecQ o .circular cap 0)
    (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask)) (h : Heap)
    (a : Val) (q : List Val) (n : Nat) (hn : ¬ n < cap) (sv : Val)
    (hs : QueueConcurrent.St.ofVal? sv = some { queue := a :: q, size := n, takers := [], offerers := [] })
    (x : Val) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG)
      ({ fib := childF rt cbs, heap := { h with refs := [sv] }, fibers := fs }, scriptIO o 0 (Op.toVal (.tryOffer x) :: rest))
      (cB o rt cbs fs (hEv h (ev evTryOffered 0 (.pair x (.bool true)))) (q ++ [x]) n rest) := by
  obtain ⟨ho, hf⟩ := hq
  refine chain_eq (T := ?T) ?c ?e
  case c =>
    simp only [cB, childF, stQ, hOff, hEv, hEvD, ev, evTryOffered]
    msym_run_q 7
  case e => cases rest <;> rfl

/-- `tryOffer x` on a full circular buffer: `tryOffered (x, true)`, head dropped, `x` appended. -/
theorem tryOffer_full_circular (o : Nat) (cap : Nat) (hq : QueueDec.DecQ o .circular cap 0)
    (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask)) (h : Heap)
    (a : Val) (q : List Val) (n : Nat) (hn : ¬ n < cap) (x : Val) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG)
      (cB o rt cbs fs h (a :: q) n (Op.toVal (.tryOffer x) :: rest))
      (cB o rt cbs fs (hEv h (ev evTryOffered 0 (.pair x (.bool true)))) (q ++ [x]) n rest) :=
  tryOffer_full_circular_aux o cap hq rt cbs fs h a q n hn _ (st_ofVal_stQ (a :: q) n) x rest

/-! ## Blocking ops: the child suspends, nothing enqueued

The end states are exact (review batch 27, N6): every field of the fiber entry and of the heap.
The child registers itself in the queue state (`takers` or `offerers` hold the new `Deferred`
cell `d = h.deferreds.length`), allocates one cont cell (`c = h.conts.length`, state `waiting`,
fiber 1) and one callback handle (`h.handles`, on the `Deferred` cell), and suspends with the
finalizers of `Deferred.get` (`IODeferred`) and of the queue cleanup on its stack. -/

/-- The finalizers of a child suspended in `Deferred.get` on cell `d` (cont cell `c`, handle
`hd`), under the queue cleanup closure `cl`. -/
def blockedFins (c d hd : Nat) (cl : QueueConcurrent.QC) : List IO :=
  [IO.delay (Fn.rt (RtFn.monitorDeregister c)),
   IO.delay (Fn.rt (RtFn.contGetFin c)),
   (IO.delay (Fn.rt (RtFn.deferredClear d hd))).evalOn 0,
   ((IO.delay cl.fn).flatMap QueueConcurrent.QC.flattenK.fn).evalOn 0]

/-- The heap after a blocking op: the queue state `sv`, one more event list `out`, the cont cell
`c = h.conts.length` in state `waiting` (fiber 1), one handle, the `Deferred` cell
`d = h.deferreds.length` with the callback `(h.handles, c)`. Ready list unchanged. -/
def hBlocked (h : Heap) (sv : Val) (out : List Val) : Heap :=
  { h with
    refs := [sv],
    conts := (h.conts ++ ([{ fiber := 1, wasFinalizing := false }] : List ContState)).set h.conts.length
      ({ fiber := 1, value := ContVal.waiting, wasFinalizing := false } : ContState),
    handles := h.handles + 1, out := out,
    deferreds := (h.deferreds ++ ([{ }] : List DeferredCell)).set h.deferreds.length
      ({ callbacks := [(h.handles, h.conts.length)] } : DeferredCell) }

/-- The child entry suspended in a blocking op (`os`: object stack, `cl`: queue cleanup, `ks`:
continuation stack). -/
def childBlocked (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (h : Heap) (os : List ObjEntry)
    (cl : QueueConcurrent.QC) (ks : List ContK) : Fiber CounterMask :=
  { id := 1, objectState := os,
    finalizers := blockedFins h.conts.length h.deferreds.length h.handles cl,
    callbacks := cbs, resumeTag := rt, resumeIO := none, conts := ks, mask := {}, suspended := true }

/-- The exact end state of `take` on an empty queue. -/
def takeBlocked (o : Nat) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask))
    (h : Heap) (n : Nat) (rest : List Val) : SingleFiber.LState CounterMask :=
  ({ fib := childBlocked rt cbs h
        [.fn (QueueConcurrent.QC.thenD (QueueConcurrent.dTakeAgain o 1 1)).fn, .fn (QH.recK 0 evTook).fn,
          .fn (QH.next o 0 (listV rest)).fn]
        (.cleanupTake o h.deferreds.length)
        [.onCancelK, .onCancelK, .unmaskK, .onCancelK, .uncancelableK, .unmaskK, .onCancelK, .flatMapK,
          .uncancelableK, .unmaskK, .mapK, .uncancelableK, .flatMapK, .runTerminusK],
     heap := hBlocked h
        (QueueConcurrent.St.toVal { queue := [], size := n, takers := [h.deferreds.length], offerers := [] })
        h.out,
     fibers := fs }, .endFiber)

/-- The exact end state of `offer x` on a full bounded queue. -/
def offerBlocked (o : Nat) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask))
    (h : Heap) (q : List Val) (n : Nat) (x : Val) (rest : List Val) : SingleFiber.LState CounterMask :=
  ({ fib := childBlocked rt cbs h
        [.fn (QueueConcurrent.QC.thenD (QueueConcurrent.dOfferAgain o x 1 1)).fn,
          .fn (QH.recC 0 evOffered x).fn, .fn (QH.next o 0 (listV rest)).fn]
        (.cleanupOffer o h.deferreds.length)
        [.onCancelK, .onCancelK, .unmaskK, .onCancelK, .uncancelableK, .unmaskK, .flatMapK, .onCancelK,
          .uncancelableK, .unmaskK, .mapK, .uncancelableK, .flatMapK, .runTerminusK],
     heap := hBlocked h
        (QueueConcurrent.St.toVal { queue := q, size := n, takers := [], offerers := [h.deferreds.length] })
        (ev evOfferStart 0 x :: h.out),
     fibers := fs }, .endFiber)

/-- `offer x` on a full bounded queue: the child suspends on its offerer `Deferred`
(`Q:524-538`) with `offerStart` recorded; it does not enqueue a task. Exact end state. -/
theorem offer_full_bounded_blocks (o : Nat) (cap : Nat) (hq : QueueDec.DecQ o .bounded cap 0)
    (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask)) (h : Heap)
    (q : List Val) (n : Nat) (hn : ¬ n < cap) (x : Val) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG) (cB o rt cbs fs h q n (Op.toVal (.offer x) :: rest))
      (offerBlocked o rt cbs fs h q n x rest) := by
  obtain ⟨ho, hf⟩ := hq
  refine chain_eq (T := ?T) ?c ?e
  case c => unfold cB childF stQ; msym_run_q 40
  case e => cases rest <;> rfl

/-- `take` on an empty queue: the child suspends on its taker `Deferred` (`Q:448-467`); no
event, no task enqueued. Exact end state. -/
theorem take_empty_blocks (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : QueueDec.DecQ o k cap 0)
    (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask)) (h : Heap)
    (n : Nat) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG) (cB o rt cbs fs h [] n (Op.toVal .take :: rest))
      (takeBlocked o rt cbs fs h n rest) := by
  obtain ⟨ho, hf⟩ := hq
  refine chain_eq (T := ?T) ?c ?e
  case c => unfold cB childF stQ; msym_run_q 40
  case e => cases rest <;> rfl

/-- The facts that the old statements gave (8 fields), from the exact end state. -/
theorem takeBlocked_facts (o : Nat) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb))
    (fs : List (Fiber CounterMask)) (h : Heap) (n : Nat) (rest : List Val) :
    let T := takeBlocked o rt cbs fs h n rest
    T.2 = .endFiber ∧ T.1.fib.suspended = true ∧ T.1.fib.outcome = none ∧
      T.1.heap.out = h.out ∧ T.1.heap.ready = h.ready ∧
      T.1.heap.broken = h.broken ∧ T.1.fibers = fs ∧ T.1.fib.id = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem offerBlocked_facts (o : Nat) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb))
    (fs : List (Fiber CounterMask)) (h : Heap) (q : List Val) (n : Nat) (x : Val) (rest : List Val) :
    let T := offerBlocked o rt cbs fs h q n x rest
    T.2 = .endFiber ∧ T.1.fib.suspended = true ∧ T.1.fib.outcome = none ∧
      T.1.heap.out = ev evOfferStart 0 x :: h.out ∧ T.1.heap.ready = h.ready ∧
      T.1.heap.broken = h.broken ∧ T.1.fibers = fs ∧ T.1.fib.id = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end CatsEffectInLean.Proofs.Phase8.QueueChild
