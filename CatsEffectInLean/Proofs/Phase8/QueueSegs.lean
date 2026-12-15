import Lean
import CatsEffectInLean.Proofs.Phase8.QueueChild
import CatsEffectInLean.Proofs.Phase8.JoinRoot

/-!
# More segments of the Queue harness (Phase 8 batch 8.8, track Q3)

Segments of the start-then-join harness (`Props/Phase7/Queue.lean`) that track Q2 left open
(raw note `2026-12-15-phase8-track-q2-notes.md`):

* the child's start (`run()` of the new fiber entry, `execR`) gives the script boundary `cB`;
* the end of the script: the child's `done` with no callback, with the root's join callback on a
  cont cell in state `initial` (the root has not suspended yet: the cell gets the result), and
  with the cell in state `waiting` (the root is suspended in `contGet`: the callback wakes it,
  `rootWoken`, and enqueues it);
* `cede` in the child: one step to `IO.cede`, the `MCStep` facts, and the `run()` after the
  `cedeR` resume tag;
* the root join paths where the child finishes during the join (positions `jp1` .. `jp7` of the
  root protocol, `JoinRoot.j0_to_j8`): with the child done before `joinReg`, `joinReg` returns
  `Right(outcome)`; with the callback registered and the cell holding the result, `contGet`
  returns at once;
* the root drain loop, by induction on the queue contents.

All chains have a free frame, as in `QueueChild.lean` and `JoinRoot.lean`. Model sources:
`IOFiber.done`, `runOutcomeCb`, `contCallback` (`Model/Step.lean`; `FIB:1092-1126`,
`FIB:728-748`), `rtCall` `joinReg`/`joinSel` (`IO.scala:1357-1361`, `FIB:176-193`).
-/

namespace CatsEffectInLean.Proofs.Phase8.QueueSegs

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Proofs.Phase8.MChain CatsEffectInLean.Proofs.Phase8.MSymRun
open CatsEffectInLean.Proofs.Phase8.SeqEnv
open CatsEffectInLean.Proofs.Phase8.QueueChild CatsEffectInLean.Proofs.Phase8.JoinRoot
open CatsEffectInLean.Proofs.Phase8 (QueueDec.DecQ)
open CatsEffectInLean.Std

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-! ## The child's start -/

/-- The child fiber entry as `start` makes it (`Fiber.new`, `FIB:894-900`: no callback), with
the callbacks that the root may have pushed since (`cbs`). -/
def childNew (o : Nat) (ss : List Val) (cbs : List (Nat × OutcomeCb)) : Fiber CounterMask :=
  { id := 1, callbacks := cbs, resumeIO := some (scriptIO o 0 ss), mask := {} }

/-- `run()` of the new child entry (`execR`, `FIB:1386-1399`): the script starts at the
boundary `cB` with the empty queue state. -/
theorem childNew_resume (o : Nat) (ss : List Val) (cbs : List (Nat × OutcomeCb)) (h : Heap)
    (fs : List (Fiber CounterMask)) :
    resume {} counterMaskModel (envOfG qG)
      { fib := childNew o ss cbs, heap := { h with refs := [stQ [] 0] }, fibers := fs } =
      .continue ⟨(cB o .execR cbs fs h [] 0 ss).1, (cB o .execR cbs fs h [] 0 ss).2, 512, 1024, false⟩ := by
  rfl

/-! ## The end of the script: `done` -/

/-- The child entry after `done(Succeeded(()))` (`FIB:1097-1120`): outcome set, callbacks
cleared, stacks cleared, resume tag `doneR`. -/
def childDone : Fiber CounterMask :=
  { id := 1, resumeTag := .doneR, resumeIO := none, mask := {}, outcome := some (.succeeded .unit) }

/-- The child at the end of its script with no callback (the root has not joined yet). -/
theorem child_end_none (o : Nat) (rt : ResumeTag) (fs : List (Fiber CounterMask)) (h : Heap)
    (q : List Val) (n : Nat) :
    MChain {} counterMaskModel (envOfG qG) (cB o rt [] fs h q n [])
      ({ fib := childDone, heap := { h with refs := [stQ q n] }, fibers := fs }, .endFiber) := by
  unfold cB childF stQ childDone
  msym_run_q 5

/-- The cont cell of the root's join before the root suspends (`IOCont` state `initial`). -/
def cellInit : ContState := { fiber := 0, value := .initial, wasFinalizing := false }

/-- The cont cell of the root's join after the child's callback (`Right(outcome)`). -/
def cellRes : ContState :=
  { fiber := 0, value := .result (.right (Val.ocSucceeded .unit)), wasFinalizing := false }

/-- The cont cell of the root's join while the root is suspended in `contGet`. -/
def cellWait : ContState := { fiber := 0, value := .waiting, wasFinalizing := false }

/-- The trace after the child's join callback ran. -/
def trJoin (h : Heap) (j : Nat) : List TraceEv :=
  .outcomeCb (.join j) (.succeeded .unit) :: h.trace

/-- The child at the end of its script; the root's join callback `(hd + 1, join j)` is
registered and its cell is `initial` (the root has not reached `contGet`): the cell gets the
result (`FIB:740`, CAS(null, result)); no task is enqueued. -/
theorem child_end_initial (o : Nat) (rt : ResumeTag) (fs : List (Fiber CounterMask)) (h : Heap)
    (q : List Val) (n hd j : Nat) (hj : h.conts[j]? = some cellInit) :
    MChain {} counterMaskModel (envOfG qG) (cB o rt [(hd + 1, .join j)] fs h q n [])
      ({ fib := childDone,
         heap := { h with refs := [stQ q n], trace := trJoin h j, conts := h.conts.set j cellRes },
         fibers := fs }, .endFiber) := by
  unfold cB childF stQ childDone trJoin cellRes
  unfold cellInit at hj
  msym_run_q 5

/-- The child at the end of its script; the root is suspended in `contGet` on cell `j`
(`JoinRoot.rootWait`): the callback sets the result and wakes the root (`FIB:740-748`,
`FIB:667-693`): the root entry becomes `rootWoken` and fiber 0 is enqueued. -/
theorem child_end_waiting (o o' : Nat) (rt rt' : ResumeTag) (c : Fiber CounterMask) (h h0 : Heap)
    (q : List Val) (n hd j : Nat) (hj : h.conts[j]? = some cellWait) :
    MChain {} counterMaskModel (envOfG qG) (cB o rt [(hd + 1, .join j)] [rootWait o' rt' h0, c] h q n [])
      ({ fib := childDone,
         heap := { h with refs := [stQ q n], trace := trJoin h j, conts := h.conts.set j cellRes,
                          ready := h.ready ++ [.fiber 0] },
         fibers := [rootWoken o' rt' h0 (Val.ocSucceeded .unit), c] }, .endFiber) := by
  unfold cB childF stQ childDone trJoin cellRes rootWoken rootWait
  unfold cellWait at hj
  msym_run_q 5

/-! ## `cede` in the child

For any heap `H` (so for both families: `cB` and `cBs` are `cBH` with the queue state in
`H.refs`). -/

/-- The child at a script boundary with heap `H`. -/
def cBH (o : Nat) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask))
    (H : Heap) (s : List Val) : SingleFiber.LState CounterMask :=
  ({ fib := childF rt cbs, heap := H, fibers := fs }, scriptIO o 0 s)

theorem cB_eq (o : Nat) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask))
    (h : Heap) (q : List Val) (n : Nat) (s : List Val) :
    cB o rt cbs fs h q n s = cBH o rt cbs fs { h with refs := [stQ q n] } s := rfl

/-- The child at `IO.cede` of a `cede` op (after the `flatMap` push). -/
def cedeAt (o : Nat) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask))
    (H : Heap) (rest : List Val) : SingleFiber.LState CounterMask :=
  ({ fib := { id := 1, objectState := [.fn (QH.next o 0 (listV rest)).fn], callbacks := cbs,
              resumeTag := rt, resumeIO := none, conts := [.flatMapK, .runTerminusK], mask := {} },
     heap := H, fibers := fs }, .cede)

theorem cede_seg (o : Nat) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask))
    (H : Heap) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG) (cBH o rt cbs fs H (Op.toVal .cede :: rest))
      (cedeAt o rt cbs fs H rest) := by
  unfold cBH childF cedeAt
  msym_run_q 1

/-- The `MCStep` facts of `cedeAt`: the next iteration yields with `cedeR` (or auto-yields). -/
theorem cede_mcstep (o : Nat) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask))
    (H : Heap) (rest : List Val) :
    MultiFiber.MCStep (cedeAt o rt cbs fs H rest) := ⟨rfl, rfl⟩

/-- `run()` after `cede` (`cedeR`, `FIB:1453-1455`): `succeeded(())` pops the `flatMap` and the
script goes on at the boundary with resume tag `cedeR`, for any heap `H'` and table `fs'`. -/
theorem cede_resume (o : Nat) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs fs' : List (Fiber CounterMask))
    (H H' : Heap) (rest : List Val) :
    resume {} counterMaskModel (envOfG qG)
      { fib := { (cedeAt o rt cbs fs H rest).1.fib with resumeTag := .cedeR }, heap := H', fibers := fs' } =
      .continue ⟨(cBH o .cedeR cbs fs' H' rest).1, (cBH o .cedeR cbs fs' H' rest).2, 512, 1024, false⟩ := by
  refine Eq.trans (b := ?R) ?a ?b
  case a => unfold cedeAt; msym_eq
  case b => cases rest <;> rfl

/-! ## Root join positions, and the child finishing during the join

The positions of `JoinRoot.j0_to_j8` (after 1 .. 7 steps), with a free frame: resume tag `rt`,
heap `H`, fiber table `fs`, cont cell index `c` (allocated at step 3) and handle `hd`
(taken at step 5). Each later position is a function of these variables, so a state where the
child changed the heap in between is again a position. -/

/-- The object stack of the root during the join: the `joinRec` continuation. -/
def osJ (o : Nat) : List ObjEntry := [.fn (QH.joinRec o (listV [.fiber 1]) 0 (listV [])).fn]

/-- Position 1: after the `joinNext` call (the child had no outcome then). -/
def jp1 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) : SingleFiber.LState CounterMask :=
  ({ fib := rootF rt, heap := H, fibers := fs },
    .flatMap (.ioCont (.rt (.join 1))) (QH.joinRec o (listV [.fiber 1]) 0 (listV [])).fn)

/-- Position 2: at `IOCont` (before the cell is allocated). -/
def jp2 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) : SingleFiber.LState CounterMask :=
  ({ fib := { rootF rt with objectState := osJ o, conts := [.flatMapK, .runTerminusK] }, heap := H, fibers := fs },
    .ioCont (.rt (.join 1)))

/-- Position 3: cell `c` allocated. -/
def jp3 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) (c : Nat) : SingleFiber.LState CounterMask :=
  ({ fib := { rootF rt with objectState := osJ o, conts := [.flatMapK, .runTerminusK] }, heap := H, fibers := fs },
    .uncancelable (.rt (.joinUnc 1 c)))

/-- The root entry inside `uncancelable` (positions 4, 5). -/
def rootUnc (o : Nat) (rt : ResumeTag) : Fiber CounterMask :=
  { rootF rt with objectState := osJ o, conts := [.uncancelableK, .flatMapK, .runTerminusK], mask := { masks := 1 } }

/-- Position 4: before `joinReg`. -/
def jp4 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) (c : Nat) : SingleFiber.LState CounterMask :=
  ({ fib := rootUnc o rt, heap := H, fibers := fs },
    .flatMap (.delay (.rt (.joinReg 1 c))) (.rt (.joinSel 1 c 1 0)))

/-- Position 5: the callback `(hd, join c)` is registered. -/
def jp5 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) (c hd : Nat) : SingleFiber.LState CounterMask :=
  ({ fib := rootUnc o rt, heap := H, fibers := fs },
    .onCancel (.unmaskRunLoop (.contGet c) 1 0) (.delay (.rt (.joinClear 1 hd))))

/-- Position 6: the `joinClear` finalizer is pushed. -/
def jp6 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) (c hd : Nat) : SingleFiber.LState CounterMask :=
  ({ fib := { rootUnc o rt with finalizers := [(IO.delay (.rt (.joinClear 1 hd))).evalOn 0],
                                conts := [.onCancelK, .uncancelableK, .flatMapK, .runTerminusK] },
     heap := H, fibers := fs },
    .unmaskRunLoop (.contGet c) 1 0)

/-- Position 7: at `contGet` (unmasked). -/
def jp7 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) (c hd : Nat) : SingleFiber.LState CounterMask :=
  ({ fib := { rootUnc o rt with finalizers := [(IO.delay (.rt (.joinClear 1 hd))).evalOn 0],
                                conts := [.unmaskK, .onCancelK, .uncancelableK, .flatMapK, .runTerminusK], mask := {} },
     heap := H, fibers := fs },
    .contGet c)

/-- The heap after the root records `joined` with value `a`. -/
def hJoined (H : Heap) (a : Val) : Heap := { H with out := (Val.nat 7).pair ((Val.nat 0).pair a) :: H.out }

/-- The cell that `IOCont` allocates (`FIB:642`). -/
def cell0 : ContState := { fiber := 0, wasFinalizing := false }

/-- Child done at position 1: the root allocates its cell, `joinReg` sees the outcome and
returns `Right(outcome)` (`FIB:191-192`, `IO.scala:1359`); the root records `joined`. -/
theorem jp1_done (o : Nat) (rt : ResumeTag) (H : Heap) (g c : Fiber CounterMask) (oc : Outcome) :
    MChain {} counterMaskModel (envOfG qG) (jp1 o rt H [g, { c with outcome := some oc }])
      (jn o rt (hJoined { H with conts := H.conts ++ [cell0] } oc.toVal) [g, { c with outcome := some oc }]) := by
  unfold jp1 jn hJoined rootF cell0
  msym_run 12

theorem jp2_done (o : Nat) (rt : ResumeTag) (H : Heap) (g c : Fiber CounterMask) (oc : Outcome) :
    MChain {} counterMaskModel (envOfG qG) (jp2 o rt H [g, { c with outcome := some oc }])
      (jn o rt (hJoined { H with conts := H.conts ++ [cell0] } oc.toVal) [g, { c with outcome := some oc }]) := by
  unfold jp2 jn hJoined rootF cell0 osJ
  msym_run 12

theorem jp3_done (o : Nat) (rt : ResumeTag) (H : Heap) (g c : Fiber CounterMask) (oc : Outcome) (ci : Nat) :
    MChain {} counterMaskModel (envOfG qG) (jp3 o rt H [g, { c with outcome := some oc }] ci)
      (jn o rt (hJoined H oc.toVal) [g, { c with outcome := some oc }]) := by
  unfold jp3 jn hJoined rootF osJ
  msym_run 12

theorem jp4_done (o : Nat) (rt : ResumeTag) (H : Heap) (g c : Fiber CounterMask) (oc : Outcome) (ci : Nat) :
    MChain {} counterMaskModel (envOfG qG) (jp4 o rt H [g, { c with outcome := some oc }] ci)
      (jn o rt (hJoined H oc.toVal) [g, { c with outcome := some oc }]) := by
  unfold jp4 jn hJoined rootUnc rootF osJ
  msym_run 12

/-- Callback registered, the child finished, the cell holds the result: `contGet` returns at
once (position 5). -/
theorem jp5_res (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) (ci hd : Nat)
    (hc : H.conts[ci]? = some cellRes) :
    MChain {} counterMaskModel (envOfG qG) (jp5 o rt H fs ci hd)
      (jn o rt (hJoined H (Val.ocSucceeded .unit)) fs) := by
  unfold jp5 jn hJoined rootUnc rootF osJ
  unfold cellRes at hc
  msym_run 16

theorem jp6_res (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) (ci hd : Nat)
    (hc : H.conts[ci]? = some cellRes) :
    MChain {} counterMaskModel (envOfG qG) (jp6 o rt H fs ci hd)
      (jn o rt (hJoined H (Val.ocSucceeded .unit)) fs) := by
  unfold jp6 jn hJoined rootUnc rootF osJ
  unfold cellRes at hc
  msym_run 16

theorem jp7_res (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) (ci hd : Nat)
    (hc : H.conts[ci]? = some cellRes) :
    MChain {} counterMaskModel (envOfG qG) (jp7 o rt H fs ci hd)
      (jn o rt (hJoined H (Val.ocSucceeded .unit)) fs) := by
  unfold jp7 jn hJoined rootUnc rootF osJ
  unfold cellRes at hc
  msym_run 16


/-! ## The root join positions one step at a time

The steps of `JoinRoot.j0_to_j8` between the positions, each for a free frame. Only the steps
that read shared data have hypotheses: `joinReg` reads the child's outcome (none), `contGet`
reads the cell (`initial`). So a step of the child between two root positions (it may append
cells, take handles, change its own entry) leaves the root at a position of the same kind. -/

/-- The root entry suspended in `contGet` on cell `c` with the join handle `hd`. -/
def rootWaitG (o : Nat) (rt : ResumeTag) (c hd : Nat) : Fiber CounterMask :=
  { id := 0, objectState := osJ o,
    finalizers := [IO.delay (Fn.rt (RtFn.monitorDeregister c)), IO.delay (Fn.rt (RtFn.contGetFin c)),
      (IO.delay (Fn.rt (RtFn.joinClear 1 hd))).evalOn 0],
    callbacks := [(0, OutcomeCb.root)], resumeTag := rt, resumeIO := none,
    conts := [.onCancelK, .onCancelK, .unmaskK, .onCancelK, .uncancelableK, .flatMapK, .runTerminusK],
    mask := {}, suspended := true }

theorem rootWait_eq (o : Nat) (rt : ResumeTag) (h : Heap) :
    rootWait o rt h = rootWaitG o rt h.conts.length h.handles := rfl

/-- Position 8: suspended; the cell is `waiting`. -/
def jp8 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) (c hd : Nat) : SingleFiber.LState CounterMask :=
  ({ fib := rootWaitG o rt c hd, heap := { H with conts := H.conts.set c cellWait }, fibers := fs }, .endFiber)

theorem j0_jp1 (o : Nat) (rt : ResumeTag) (g c : Fiber CounterMask) (H : Heap) :
    MChain {} counterMaskModel (envOfG qG) (j0 o rt g c H) (jp1 o rt H [g, { c with outcome := none }]) := by
  unfold j0 jp1 rootF
  msym_run 1

theorem jp1_jp2 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) :
    MChain {} counterMaskModel (envOfG qG) (jp1 o rt H fs) (jp2 o rt H fs) := by
  unfold jp1 jp2 rootF osJ
  msym_run 1

theorem jp2_jp3 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) :
    MChain {} counterMaskModel (envOfG qG) (jp2 o rt H fs)
      (jp3 o rt { H with conts := H.conts ++ [cell0] } fs H.conts.length) := by
  unfold jp2 jp3 rootF osJ cell0
  msym_run 1

theorem jp3_jp4 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) (ci : Nat) :
    MChain {} counterMaskModel (envOfG qG) (jp3 o rt H fs ci) (jp4 o rt H fs ci) := by
  unfold jp3 jp4 rootUnc rootF osJ
  msym_run 1

/-- `joinReg` with the child not done: the callback `(H.handles, join c)` is pushed on the
child entry, the handle counter goes up. -/
theorem jp4_jp5 (o : Nat) (rt : ResumeTag) (H : Heap) (g c : Fiber CounterMask) (ci : Nat) :
    MChain {} counterMaskModel (envOfG qG) (jp4 o rt H [g, { c with outcome := none }] ci)
      (jp5 o rt { H with handles := H.handles + 1 }
        [g, { c with outcome := none, callbacks := (H.handles, .join ci) :: c.callbacks }] ci H.handles) := by
  unfold jp4 jp5 rootUnc rootF osJ
  msym_run 2

theorem jp5_jp6 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) (ci hd : Nat) :
    MChain {} counterMaskModel (envOfG qG) (jp5 o rt H fs ci hd) (jp6 o rt H fs ci hd) := by
  unfold jp5 jp6 rootUnc rootF osJ
  msym_run 1

theorem jp6_jp7 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) (ci hd : Nat) :
    MChain {} counterMaskModel (envOfG qG) (jp6 o rt H fs ci hd) (jp7 o rt H fs ci hd) := by
  unfold jp6 jp7 rootUnc rootF osJ
  msym_run 1

/-- `contGet` on an `initial` cell: the cell becomes `waiting` and the root suspends. -/
theorem jp7_jp8 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) (ci hd : Nat)
    (hc : H.conts[ci]? = some cell0) :
    MChain {} counterMaskModel (envOfG qG) (jp7 o rt H fs ci hd) (jp8 o rt H fs ci hd) := by
  unfold jp7 jp8 rootUnc rootF osJ rootWaitG cellWait
  unfold cell0 at hc
  msym_run 4


/-! ## The root drain loop

After the join and the cancel of the done child (`JoinRoot.jn_to_cn`), the root drains the
queue with `tryTake` until `None` (`drainIO`, harness step 5). One theorem per turn of the loop,
then the whole loop by induction on the contents (with the size field equal to the length). -/

/-- The root at `drainIO`. -/
def dr (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) : SingleFiber.LState CounterMask :=
  ({ fib := rootF rt, heap := H, fibers := fs }, drainIO o)

/-- The root entry after `done(Succeeded(()))`. -/
def rootDone : Fiber CounterMask :=
  { id := 0, resumeTag := .doneR, resumeIO := none, mask := {}, outcome := some (.succeeded .unit) }

theorem cn_dr (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) :
    MChain {} counterMaskModel (envOfG qG) (cn o rt H fs) (dr o rt H fs) := by
  unfold cn dr rootF
  msym_run 2

theorem dr_some_aux (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : QueueDec.DecQ o k cap 0)
    (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) (a : Val) (q : List Val) (m : Nat) (sv : Val)
    (hs : QueueConcurrent.St.ofVal? sv = some { queue := a :: q, size := m + 1, takers := [], offerers := [] }) :
    MChain {} counterMaskModel (envOfG qG) (dr o rt { H with refs := [sv] } fs)
      (dr o rt { H with refs := [stQ q m], out := ev evDrained 0 a :: H.out } fs) := by
  obtain ⟨ho, hf⟩ := hq
  refine chain_eq (T := ?T) ?c ?e
  case c => unfold dr rootF; msym_run_q 4
  case e => unfold dr drainIO QueueFactory.tryTakeIO; rw [hf]; rfl

/-- One turn of the drain: `tryTake` gives `Some(a)`, the root records `drained a`. -/
theorem dr_some (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : QueueDec.DecQ o k cap 0)
    (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) (a : Val) (q : List Val) (m : Nat) :
    MChain {} counterMaskModel (envOfG qG) (dr o rt { H with refs := [stQ (a :: q) (m + 1)] } fs)
      (dr o rt { H with refs := [stQ q m], out := ev evDrained 0 a :: H.out } fs) :=
  dr_some_aux o k cap hq rt H fs a q m _ (st_ofVal_stQ (a :: q) (m + 1))

/-- The last turn: `tryTake` gives `None`; the root ends `Succeeded(())` (`FIB:1492-1495`); its
`root` callback logs one trace event. -/
theorem dr_none (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : QueueDec.DecQ o k cap 0)
    (rt : ResumeTag) (H : Heap) (fs : List (Fiber CounterMask)) (n : Nat) :
    MChain {} counterMaskModel (envOfG qG) (dr o rt { H with refs := [stQ [] n] } fs)
      ({ fib := rootDone,
         heap := { H with refs := [stQ [] n], trace := .outcomeCb .root (.succeeded .unit) :: H.trace },
         fibers := fs }, .endFiber) := by
  obtain ⟨ho, hf⟩ := hq
  unfold dr rootF stQ rootDone
  msym_run_q 14

/-- The drained events of contents `q`, newest first. -/
def drainedOut (q : List Val) : List Val := (q.map (ev evDrained 0)).reverse

/-- The whole drain loop for contents `q` with the size field `q.length`. -/
theorem dr_loop (o : Nat) (k : QueueConcurrent.Kind) (cap : Nat) (hq : QueueDec.DecQ o k cap 0)
    (rt : ResumeTag) (fs : List (Fiber CounterMask)) :
    ∀ (q : List Val) (H : Heap),
    MChain {} counterMaskModel (envOfG qG) (dr o rt { H with refs := [stQ q q.length] } fs)
      ({ fib := rootDone,
         heap := { H with refs := [stQ [] 0], out := drainedOut q ++ H.out,
                          trace := .outcomeCb .root (.succeeded .unit) :: H.trace },
         fibers := fs }, .endFiber)
  | [], H => dr_none o k cap hq rt H fs 0
  | a :: q, H => by
    have h1 := dr_some o k cap hq rt H fs a q q.length
    have h2 := dr_loop o k cap hq rt fs q { H with refs := [stQ q q.length], out := ev evDrained 0 a :: H.out }
    have e : drainedOut (a :: q) ++ H.out = drainedOut q ++ (ev evDrained 0 a :: H.out) := by
      simp [drainedOut]
    rw [e]
    exact h1.trans h2


/-! ## `Synchronous`: the child's ops on an empty sync state

The queue object is a free id `o` with the decoder equations of a `Synchronous` object
(`QueueDec.DecS o 0`, proven for the real object by `QueueDec.decS_syncObjId`). With one fiber
on the queue, the state stays `SyncState(offerers = [], takers = [])` (`Q:379`): `tryOffer` is
`false` (no taker, `Q:274-290`), `tryTake` is `None` (no offerer, `Q:347-353`), `size` is `0`,
and `offer` and `take` block. -/

/-- The child at a script boundary of a `Synchronous` queue (empty state). -/
def cBs (o : Nat) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask))
    (h : Heap) (s : List Val) : SingleFiber.LState CounterMask :=
  ({ fib := childF rt cbs, heap := { h with refs := [QueueConcurrent.SSt.empty.toVal] }, fibers := fs },
    scriptIO o 0 s)

theorem s_tryOffer (o : Nat) (hq : QueueDec.DecS o 0) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb))
    (fs : List (Fiber CounterMask)) (h : Heap) (x : Val) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG) (cBs o rt cbs fs h (Op.toVal (.tryOffer x) :: rest))
      (cBs o rt cbs fs (hEv h (ev evTryOffered 0 (.pair x (.bool false)))) rest) := by
  obtain ⟨ho, hf⟩ := hq
  refine chain_eq (T := ?T) ?c ?e
  case c => unfold cBs childF QueueConcurrent.SSt.empty QueueConcurrent.SSt.toVal; msym_run_q 7
  case e => cases rest <;> rfl

theorem s_tryTake (o : Nat) (hq : QueueDec.DecS o 0) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb))
    (fs : List (Fiber CounterMask)) (h : Heap) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG) (cBs o rt cbs fs h (Op.toVal .tryTake :: rest))
      (cBs o rt cbs fs (hEv h (ev evTryTook 0 .none)) rest) := by
  obtain ⟨ho, hf⟩ := hq
  refine chain_eq (T := ?T) ?c ?e
  case c => unfold cBs childF QueueConcurrent.SSt.empty QueueConcurrent.SSt.toVal; msym_run_q 8
  case e => cases rest <;> rfl

theorem s_size (o : Nat) (hq : QueueDec.DecS o 0) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb))
    (fs : List (Fiber CounterMask)) (h : Heap) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG) (cBs o rt cbs fs h (Op.toVal .size :: rest))
      (cBs o rt cbs fs (hEv h (ev evSize 0 (.nat 0))) rest) := by
  obtain ⟨ho, hf⟩ := hq
  refine chain_eq (T := ?T) ?c ?e
  case c => unfold cBs childF QueueConcurrent.SSt.empty QueueConcurrent.SSt.toVal; msym_run_q 5
  case e => cases rest <;> rfl

/-- The finalizers of a child suspended in `Deferred.get` of a `Synchronous` op (`cl`: the
cleanup term). -/
def sBlockedFins (c d hd : Nat) (cl : IO) : List IO :=
  [IO.delay (Fn.rt (RtFn.monitorDeregister c)), IO.delay (Fn.rt (RtFn.contGetFin c)),
   (IO.delay (Fn.rt (RtFn.deferredClear d hd))).evalOn 0, cl.evalOn 0]

/-- The exact end state of `offer x` on a `Synchronous` queue with no taker: the child is in
`offerers` and suspends (`Q:259-272`). -/
def sOfferBlocked (o : Nat) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask))
    (h : Heap) (x : Val) (rest : List Val) : SingleFiber.LState CounterMask :=
  ({ fib := { id := 1,
              objectState := [.fn (QueueConcurrent.QC.sIfCommit o x 1 1).fn, .fn (QH.recC 0 evOffered x).fn,
                .fn (QH.next o 0 (listV rest)).fn],
              finalizers := sBlockedFins h.conts.length h.deferreds.length h.handles
                (IO.delay (QueueConcurrent.QC.sOfferCleanup o h.deferreds.length).fn),
              callbacks := cbs, resumeTag := rt, resumeIO := none,
              conts := [.onCancelK, .onCancelK, .unmaskK, .onCancelK, .uncancelableK, .unmaskK, .flatMapK,
                .onCancelK, .uncancelableK, .unmaskK, .mapK, .uncancelableK, .flatMapK, .runTerminusK],
              mask := {}, suspended := true },
     heap := hBlocked h
        (QueueConcurrent.SSt.toVal { offerers := [(x, h.deferreds.length)], takers := [] })
        (ev evOfferStart 0 x :: h.out),
     fibers := fs }, .endFiber)

/-- The exact end state of `take` on a `Synchronous` queue with no offerer: the child is in
`takers` and suspends (`Q:296-326`). -/
def sTakeBlocked (o : Nat) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb)) (fs : List (Fiber CounterMask))
    (h : Heap) (rest : List Val) : SingleFiber.LState CounterMask :=
  ({ fib := { id := 1,
              objectState := [.fn QueueConcurrent.QC.sAwaitK.fn, .fn (QH.recK 0 evTook).fn,
                .fn (QH.next o 0 (listV rest)).fn],
              finalizers := sBlockedFins h.conts.length h.deferreds.length h.handles
                ((IO.delay (QueueConcurrent.QC.sRemoveListener o h.deferreds.length).fn).flatMap
                  (QueueConcurrent.QC.sIfFound h.deferreds.length).fn),
              callbacks := cbs, resumeTag := rt, resumeIO := none,
              conts := [.onCancelK, .onCancelK, .unmaskK, .onCancelK, .uncancelableK, .unmaskK, .onCancelK,
                .flatMapK, .uncancelableK, .unmaskK, .mapK, .uncancelableK, .flatMapK, .runTerminusK],
              mask := {}, suspended := true },
     heap := hBlocked h (QueueConcurrent.SSt.toVal { offerers := [], takers := [h.deferreds.length] }) h.out,
     fibers := fs }, .endFiber)

theorem s_offer_blocks (o : Nat) (hq : QueueDec.DecS o 0) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb))
    (fs : List (Fiber CounterMask)) (h : Heap) (x : Val) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG) (cBs o rt cbs fs h (Op.toVal (.offer x) :: rest))
      (sOfferBlocked o rt cbs fs h x rest) := by
  obtain ⟨ho, hf⟩ := hq
  refine chain_eq (T := ?T) ?c ?e
  case c => unfold cBs childF QueueConcurrent.SSt.empty QueueConcurrent.SSt.toVal; msym_run_q 60
  case e => cases rest <;> rfl

theorem s_take_blocks (o : Nat) (hq : QueueDec.DecS o 0) (rt : ResumeTag) (cbs : List (Nat × OutcomeCb))
    (fs : List (Fiber CounterMask)) (h : Heap) (rest : List Val) :
    MChain {} counterMaskModel (envOfG qG) (cBs o rt cbs fs h (Op.toVal .take :: rest))
      (sTakeBlocked o rt cbs fs h rest) := by
  obtain ⟨ho, hf⟩ := hq
  refine chain_eq (T := ?T) ?c ?e
  case c => unfold cBs childF QueueConcurrent.SSt.empty QueueConcurrent.SSt.toVal; msym_run_q 60
  case e => cases rest <;> rfl


/-! ## The root from the start to the join

`Sched.init` puts the root in the ready list; its first `run()` (`execR`) gives `rootStart`.
Four steps make the queue (`newAbsIO`: one `Ref` with the empty state, `Q:515`), start the
child (`start`: fiber 1 enqueued, `FIB:894-900`), and reach `joinNext` (`JoinRoot.j0`). The
`require(capacity > 0)` check of `BoundedQueue` (`Q:515`) is the hypothesis `hc`. -/

/-- The root after its first `run()`, at term `io` (resume tag and table entry free). -/
def rootStart (rt : ResumeTag) (g : Fiber CounterMask) (io : IO) : SingleFiber.LState CounterMask :=
  ({ fib := { id := 0, callbacks := [(0, .root)], resumeTag := rt, resumeIO := none,
              conts := [.runTerminusK], mask := {} },
     heap := { refs := [], ready := [] }, fibers := [g] }, io)

/-- `run()` of the root entry of `Sched.init`. -/
theorem init_resume (io : IO) :
    resume {} counterMaskModel (envOfG qG)
      { fib := Fiber.new counterMaskModel 0 .unit 0 io (some .root), heap := { refs := [], ready := [] },
        fibers := [Fiber.new counterMaskModel 0 .unit 0 io (some .root)] } =
      .continue ⟨(rootStart .execR (Fiber.new counterMaskModel 0 .unit 0 io (some .root)) io).1, io,
        512, 1024, false⟩ := rfl

/-- The end of the root's start: `joinNext` with the new child (script `ss`) and the queue
object `o`; `r0` is the queue state cell. -/
def jStart (o : Nat) (rt : ResumeTag) (g : Fiber CounterMask) (ss : List Val) (r0 : Val) :
    SingleFiber.LState CounterMask :=
  j0 o rt g (childNew o ss []) { refs := [r0], ready := [.fiber 1] }

/-- From the start to `joinNext`, `boundedForConcurrent(cap)` (with the `require` check of
`Q:515` passed). The statements use `rootIO` itself: a `rfl` proof of `rootIO k ... = ...`
with a restated closure makes the elaborator unfold `valToNat` of two different closure terms
and does not end. -/
theorem root_init_boundedConc (cap : Nat)
    (hc : ¬ (QueueConcurrent.Kind.bounded == QueueConcurrent.Kind.bounded && cap == 0) = true)
    (s : List Op) (rt : ResumeTag) (g : Fiber CounterMask) :
    MChain {} counterMaskModel (envOfG qG) (rootStart rt g (rootIO (.boundedConc cap) [s] [] (.join [0])))
      (jStart (QueueConcurrent.objId .bounded cap 0) rt g (s.map Op.toVal) (stQ [] 0)) := by
  refine chain_eq (T := ?T) ?c ?e
  case c => unfold rootStart rootIO; msym_run_q 4
  case e => cases s <;> rfl

/-- `unboundedForConcurrent` is `boundedForConcurrent(Int.MaxValue)` (`Q:101-103`). The proof
only unfolds `rootIO` and `newIO`: a `rfl` or `decide` that compares closure ids with
`intMax` makes Lean evaluate `valToNat` on a closed term with a large number and does not end. -/
theorem root_init_unboundedConc (s : List Op) (rt : ResumeTag) (g : Fiber CounterMask) :
    MChain {} counterMaskModel (envOfG qG) (rootStart rt g (rootIO .unboundedConc [s] [] (.join [0])))
      (jStart (QueueConcurrent.objId .bounded QueueFactory.intMax 0) rt g (s.map Op.toVal) (stQ [] 0)) := by
  have hc : ¬ (QueueConcurrent.Kind.bounded == QueueConcurrent.Kind.bounded && QueueFactory.intMax == 0) = true := by
    simp [QueueFactory.intMax]
  have h := root_init_boundedConc QueueFactory.intMax hc s rt g
  simp only [rootIO, QueueFactory.newIO] at h ⊢
  exact h

theorem root_init_droppingConc (cap : Nat) (s : List Op) (rt : ResumeTag) (g : Fiber CounterMask) :
    MChain {} counterMaskModel (envOfG qG) (rootStart rt g (rootIO (.droppingConc cap) [s] [] (.join [0])))
      (jStart (QueueConcurrent.objId .dropping cap 0) rt g (s.map Op.toVal) (stQ [] 0)) := by
  refine chain_eq (T := ?T) ?c ?e
  case c => unfold rootStart rootIO; msym_run_q 4
  case e => cases s <;> rfl

theorem root_init_circular (cap : Nat) (s : List Op) (rt : ResumeTag) (g : Fiber CounterMask) :
    MChain {} counterMaskModel (envOfG qG) (rootStart rt g (rootIO (.circular cap) [s] [] (.join [0])))
      (jStart (QueueConcurrent.objId .circular cap 0) rt g (s.map Op.toVal) (stQ [] 0)) := by
  refine chain_eq (T := ?T) ?c ?e
  case c => unfold rootStart rootIO; msym_run_q 4
  case e => cases s <;> rfl

theorem root_init_synchronous (s : List Op) (rt : ResumeTag) (g : Fiber CounterMask) :
    MChain {} counterMaskModel (envOfG qG) (rootStart rt g (rootIO .synchronous [s] [] (.join [0])))
      (jStart (QueueConcurrent.syncObjId 0) rt g (s.map Op.toVal) QueueConcurrent.SSt.empty.toVal) := by
  refine chain_eq (T := ?T) ?c ?e
  case c => unfold rootStart rootIO; msym_run_q 4
  case e => cases s <;> rfl

end CatsEffectInLean.Proofs.Phase8.QueueSegs
