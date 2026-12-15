import CatsEffectInLean.Proofs.Phase8.MSymRun

/-!
# Root side of the Queue harness start-then-join protocol (track Q, batch 8.6)

The Queue harness root (`Props/Phase7/Queue.lean`, `QH.joinNext`) joins child
fiber 1 after `start`. This module proves the root protocol run with a free
frame: any root resume tag `rt`, any idle fiber entry `g`, any child entry `c`
(with no outcome yet) and any heap `h`. The chain uses `MStep`, so it fits the
`MultiFiber.Spec.step` obligation shape.

Model source: `IO.joinOf`, `rtCall` join/joinUnc/joinReg, `contGet`
(`Model/Step.lean`); Scala: `IOFiber.join` and `IOCont` get at v3.7.1.
-/

namespace CatsEffectInLean.Proofs.Phase8.JoinRoot

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Proofs.Phase8.MChain CatsEffectInLean.Proofs.Phase8.MSymRun
open CatsEffectInLean.Proofs.Phase8.SeqEnv
open CatsEffectInLean.Proofs.Phase8.SingleFiber (LState)

/-- The harness root fiber entry at the start of `joinNext` (resume tag free). -/
def rootF (rt : ResumeTag) : Fiber CounterMask :=
  { id := 0, callbacks := [(0, .root)], resumeTag := rt, resumeIO := none,
    conts := [.runTerminusK], mask := {} }

/-- Root protocol start: `joinNext` with fiber 1 as the only pending fiber. -/
def j0 (o : Nat) (rt : ResumeTag) (g c : Fiber CounterMask) (h : Heap) :
    LState CounterMask :=
  ({ fib := rootF rt, heap := h, fibers := [g, { c with outcome := none }] },
    .flatMap (.pure .unit) (QH.joinNext o (listV [.fiber 1]) (listV [.nat 0])).fn)

/-- The child entry after `joinReg`: the join callback is on its list. -/
def childReg (c : Fiber CounterMask) (h : Heap) : Fiber CounterMask :=
  { c with outcome := none,
           callbacks := (h.handles, OutcomeCb.join h.conts.length) :: c.callbacks }

/-- The root fiber entry when it is suspended in `contGet`. -/
def rootWait (o : Nat) (rt : ResumeTag) (h : Heap) : Fiber CounterMask :=
  { id := 0,
    objectState :=
      [ObjEntry.fn (Fn.user (2 * valToNat ((Val.nat 54).pair ((Val.nat 15).pair ((Val.fn o).pair
        (((Val.fiber 1).pair Val.unit).pair ((Val.nat 0).pair (Val.unit.pair Val.unit)))))) + 1))],
    finalizers :=
      [IO.delay (Fn.rt (RtFn.monitorDeregister h.conts.length)),
        IO.delay (Fn.rt (RtFn.contGetFin h.conts.length)),
        (IO.delay (Fn.rt (RtFn.joinClear 1 h.handles))).evalOn 0],
    callbacks := [(0, OutcomeCb.root)], resumeTag := rt, resumeIO := none,
    conts := [ContK.onCancelK, ContK.onCancelK, ContK.unmaskK, ContK.onCancelK,
      ContK.uncancelableK, ContK.flatMapK, ContK.runTerminusK],
    mask := {}, suspended := true }

/-- The root fiber entry after the join callback woke it with outcome value `a`
(`contCallback`, `waiting` branch: FIB:740-748, FIB:675-693). -/
def rootWoken (o : Nat) (rt : ResumeTag) (h : Heap) (a : Val) : Fiber CounterMask :=
  { rootWait o rt h with suspended := false, resumeTag := .asyncContinueSuccessfulR, objectState := .val a :: (rootWait o rt h).objectState }

/-- The heap when the root is suspended: one new cont cell in state `waiting`,
one new handle. -/
def heapWait (h : Heap) : Heap :=
  { h with conts := (h.conts ++ [({ fiber := 0, wasFinalizing := false } : ContState)]).set h.conts.length
             ({ fiber := 0, value := ContVal.waiting, wasFinalizing := false } : ContState),
           handles := h.handles + 1 }

theorem heapWait_conts (h : Heap) :
    (heapWait h).conts =
      h.conts ++ [({ fiber := 0, value := ContVal.waiting, wasFinalizing := false } : ContState)] := by
  simp [heapWait]

/-- Root suspended in `contGet`: the run loop is at `endFiber` with `suspended := true`. -/
def j8 (o : Nat) (rt : ResumeTag) (g c : Fiber CounterMask) (h : Heap) : LState CounterMask :=
  ({ fib := rootWait o rt h, heap := heapWait h, fibers := [g, childReg c h] },
    IO.endFiber)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- The root join protocol, child not done: eight `MStep`s from `joinNext` to the
suspended `contGet`, for any frame. -/
theorem j0_to_j8 (o : Nat) (rt : ResumeTag) (g c : Fiber CounterMask) (h : Heap) :
    MChain {} counterMaskModel (envOfG qG) (j0 o rt g c h) (j8 o rt g c h) := by
  unfold j0 rootF j8 rootWait heapWait childReg
  msym_run 12

/-- The root after the join: the `joined` event `(7, (0, a))` is on `out`, and the root
continues with `joinNext` on the rest of the join list (empty). -/
def r0 (o : Nat) (fs : List (Fiber CounterMask)) (H : Heap) (a : Val) : LState CounterMask :=
  ({ fib := rootF .asyncContinueSuccessfulR, heap := { H with out := (Val.nat 7).pair ((Val.nat 0).pair a) :: H.out }, fibers := fs },
    .flatMap (.pure .unit) (QH.joinNext o (listV [.fiber 1]) (listV [])).fn)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- `run()` of the woken root (FIB:1403-1406, `asyncContinueSuccessfulR`): it pops the join
finalizers and the masks, records `joined`, and continues at `r0`. The frame (`h`, `H`, `fs`)
is free. -/
theorem rootWoken_resume (o : Nat) (rt : ResumeTag) (h H : Heap) (fs : List (Fiber CounterMask)) (a : Val) :
    resume {} counterMaskModel (envOfG qG) { fib := rootWoken o rt h a, heap := H, fibers := fs } =
      .continue ⟨(r0 o fs H a).1, (r0 o fs H a).2, 512, 1024, false⟩ := by
  unfold rootWoken rootWait r0 rootF
  msym_eq

/-- The root at `joinNext` with an empty join list. -/
def jn (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) : LState CounterMask :=
  ({ fib := rootF rt, heap := H, fibers := fs },
    .flatMap (.pure .unit) (QH.joinNext o (listV [.fiber 1]) (listV [])).fn)

/-- The root at `cancelNext` with an empty cancel list: the start of the drain (kind-specific). -/
def cn (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) : LState CounterMask :=
  ({ fib := rootF rt, heap := H, fibers := fs }, .flatMap (.pure .unit) (QH.cancelNext o (listV [])).fn)

/-- A fiber entry with an outcome is its own update with that outcome. -/
theorem fiber_with_outcome (c : Fiber CounterMask) (oc : Outcome) (hc : c.outcome = some oc) :
    c = { c with outcome := some oc } := by
  cases c; simp_all

theorem r0_eq_jn (o : Nat) (fs : List (Fiber CounterMask)) (H : Heap) (a : Val) :
    r0 o fs H a = jn o .asyncContinueSuccessfulR { H with out := (Val.nat 7).pair ((Val.nat 0).pair a) :: H.out } fs :=
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- An empty join list: `cancelAllIO` over `[fiber 1]`; the child is done, so its `cancel`
is `pure ()` (`IO.cancelOf`), and the root reaches the empty cancel list. -/
theorem jn_to_cn (o : Nat) (rt : ResumeTag) (H : Heap) (g c : Fiber CounterMask) (oc : Outcome) :
    MChain {} counterMaskModel (envOfG qG) (jn o rt H [g, { c with outcome := some oc }])
      (cn o rt H [g, { c with outcome := some oc }]) := by
  unfold jn cn rootF
  msym_run 4

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- The child is done before the join (`IO.joinOf t (some oc) = .pure oc.toVal`): the root
records `joined` at once, with no callback and no cont cell. -/
theorem j0_done (o : Nat) (rt : ResumeTag) (g c : Fiber CounterMask) (h : Heap) (oc : Outcome) :
    MChain {} counterMaskModel (envOfG qG)
      ({ fib := rootF rt, heap := h, fibers := [g, { c with outcome := some oc }] },
        .flatMap (.pure .unit) (QH.joinNext o (listV [.fiber 1]) (listV [.nat 0])).fn)
      (jn o rt { h with out := (Val.nat 7).pair ((Val.nat 0).pair oc.toVal) :: h.out } [g, { c with outcome := some oc }]) := by
  unfold jn rootF
  msym_run 4

end CatsEffectInLean.Proofs.Phase8.JoinRoot
