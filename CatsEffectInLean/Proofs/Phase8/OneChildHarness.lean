import CatsEffectInLean.Proofs.Phase8.QueueFamL

/-!
# The harness interface of the one-child coupling core (track Q11, batch 8.16)

The coupling proof of track Q6 (`QueueConcCore.outcomes_of_child`) is about the harness shape
"start one child fiber, join it, cancel it, drain". Two harnesses have this shape: the Queue
harness (`Props/Phase7/Queue.lean`, closures `QH`, namespace 54) and the Dequeue harness
(`Props/Phase7/Dequeue.lean`, closures `DH`, namespace 124). Their root and child states differ
only in five closure terms. This module makes the states generic in these terms:

* `HN`: the five terms of a harness (`joinNext`, `joinRec`, `cancelNext` continuations, the drain
  term, the term of a script);
* the root and child families of the core as functions of an `HN` (`HN.j0R`, `HN.jp1` ..
  `HN.jp8`, `HN.jn`, `HN.cn`, `HN.dr`, `HN.cBL`, ...). With the Queue terms they are, by
  definition, the families of `QueueSegs`, `QueueFam2`, `QueueFam3`, `QueueFamL`, `JoinRoot`;
* `Harness`: the terms, the environment, and the step facts of the root join protocol, of the
  root after the join, of the child's end, and of the woken root. These facts are `MStep` and
  `FChain` facts over the harness environment; an instance proves them by symbolic runs of the
  real environment (`QueueHI.qHI` for the Queue harness, `DequeueHI.dHI` for the Dequeue
  harness).

No fact of the core is a hypothesis about Cats Effect: each field is a step of the real model
run loop (`Model/Step.lean`) with the harness environment, proved per instance.
-/

namespace CatsEffectInLean.Proofs.Phase8.OneChildHarness

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec
open CatsEffectInLean.Proofs.Phase8.FamChain
open CatsEffectInLean.Proofs.Phase8.QueueFam (LS)
open CatsEffectInLean.Proofs.Phase8.QueueFam3 (DFr TrD TrA0)
open CatsEffectInLean.Proofs.Phase8.QueueChild (childF)
open CatsEffectInLean.Proofs.Phase8.JoinRoot (rootF)
open CatsEffectInLean.Proofs.Phase8.QueueSegs (cell0 cellInit cellRes cellWait trJoin childDone hJoined)
open CatsEffectInLean.Proofs.Phase8.QueueFamL (doneL)
open CatsEffectInLean.Proofs.Phase8.QueueFam2 (rootEnd)
open CatsEffectInLean.Proofs.Phase8.MultiFiber (MStep)

set_option autoImplicit false

abbrev CM := CounterMask
abbrev cmm : MaskModel CM := counterMaskModel

/-- The five closure terms of a one-child harness. -/
structure HN where
  /-- `_ => join the next fiber of `js`` (`QH.joinNext`, `DH.joinNext`). -/
  jNext : Nat → Val → Val → Fn
  /-- `oc => record (joined, j, oc); (join the rest)` (`QH.joinRec`, `DH.joinRec`). -/
  jRec : Nat → Val → Nat → Val → Fn
  /-- `_ => cancel the next fiber` (`QH.cancelNext`, `DH.cancelNext`). -/
  cNext : Nat → Val → Fn
  /-- The drain term of object `o` (`Queue.drainIO`, `Dequeue.drainIO`). -/
  drIO : Nat → IO
  /-- The term of script 0 on object `o` (`Queue.scriptIO o 0`, `Dequeue.scriptIO o 0`). -/
  sIO : Nat → List Val → IO

namespace HN
variable (N : HN)

/-! ## The root join protocol (`QueueSegs.jp1` .. `jp8`, `JoinRoot.j0`, `QueueFam2.j0R`) -/

/-- The object stack of the root during the join: the `joinRec` continuation. -/
def osJ (o : Nat) : List ObjEntry := [.fn (N.jRec o (listV [.fiber 1]) 0 (listV []))]

/-- `joinNext` with fiber 1 pending (`JoinRoot.j0`). -/
def j0 (o : Nat) (rt : ResumeTag) (g c : Fiber CM) (h : Heap) : LS :=
  ({ fib := rootF rt, heap := h, fibers := [g, { c with outcome := none }] },
    .flatMap (.pure .unit) (N.jNext o (listV [.fiber 1]) (listV [.nat 0])))

/-- `joinNext` at a root frame (`QueueFam2.j0R`). -/
def j0R (o : Nat) : RFr CM → LS :=
  fun w => ({ fib := rootF w.rt, heap := w.H, fibers := [w.g, w.c] },
    .flatMap (.pure .unit) (N.jNext o (listV [.fiber 1]) (listV [.nat 0])))

def jp1 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) : LS :=
  ({ fib := rootF rt, heap := H, fibers := fs },
    .flatMap (.ioCont (.rt (.join 1))) (N.jRec o (listV [.fiber 1]) 0 (listV [])))

def jp2 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) : LS :=
  ({ fib := { rootF rt with objectState := N.osJ o, conts := [.flatMapK, .runTerminusK] }, heap := H, fibers := fs },
    .ioCont (.rt (.join 1)))

def jp3 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) (c : Nat) : LS :=
  ({ fib := { rootF rt with objectState := N.osJ o, conts := [.flatMapK, .runTerminusK] }, heap := H, fibers := fs },
    .uncancelable (.rt (.joinUnc 1 c)))

/-- The root entry inside `uncancelable`. -/
def rootUnc (o : Nat) (rt : ResumeTag) : Fiber CM :=
  { rootF rt with objectState := N.osJ o, conts := [.uncancelableK, .flatMapK, .runTerminusK], mask := { masks := 1 } }

def jp4 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) (c : Nat) : LS :=
  ({ fib := N.rootUnc o rt, heap := H, fibers := fs },
    .flatMap (.delay (.rt (.joinReg 1 c))) (.rt (.joinSel 1 c 1 0)))

def jp5 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) (c hd : Nat) : LS :=
  ({ fib := N.rootUnc o rt, heap := H, fibers := fs },
    .onCancel (.unmaskRunLoop (.contGet c) 1 0) (.delay (.rt (.joinClear 1 hd))))

def jp6 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) (c hd : Nat) : LS :=
  ({ fib := { N.rootUnc o rt with finalizers := [(IO.delay (.rt (.joinClear 1 hd))).evalOn 0],
                                  conts := [.onCancelK, .uncancelableK, .flatMapK, .runTerminusK] },
     heap := H, fibers := fs },
    .unmaskRunLoop (.contGet c) 1 0)

def jp7 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) (c hd : Nat) : LS :=
  ({ fib := { N.rootUnc o rt with finalizers := [(IO.delay (.rt (.joinClear 1 hd))).evalOn 0],
                                  conts := [.unmaskK, .onCancelK, .uncancelableK, .flatMapK, .runTerminusK], mask := {} },
     heap := H, fibers := fs },
    .contGet c)

/-- The root entry suspended in `contGet` on cell `c` with the join handle `hd`. -/
def rootWaitG (o : Nat) (rt : ResumeTag) (c hd : Nat) : Fiber CM :=
  { id := 0, objectState := N.osJ o,
    finalizers := [IO.delay (Fn.rt (RtFn.monitorDeregister c)), IO.delay (Fn.rt (RtFn.contGetFin c)),
      (IO.delay (Fn.rt (RtFn.joinClear 1 hd))).evalOn 0],
    callbacks := [(0, OutcomeCb.root)], resumeTag := rt, resumeIO := none,
    conts := [.onCancelK, .onCancelK, .unmaskK, .onCancelK, .uncancelableK, .flatMapK, .runTerminusK],
    mask := {}, suspended := true }

/-- Position 8: suspended; the cell is `waiting`. -/
def jp8 (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) (c hd : Nat) : LS :=
  ({ fib := N.rootWaitG o rt c hd, heap := { H with conts := H.conts.set c cellWait }, fibers := fs }, .endFiber)

/-- The root entry after the join callback woke it with outcome value `a`. -/
def rootWokenG (o : Nat) (rt : ResumeTag) (ci hd : Nat) (a : Val) : Fiber CM :=
  let f := N.rootWaitG o rt ci hd
  { f with suspended := false, resumeTag := ResumeTag.asyncContinueSuccessfulR, objectState := ObjEntry.val a :: f.objectState }

/-- `joinNext` on the empty join list. -/
def jn (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) : LS :=
  ({ fib := rootF rt, heap := H, fibers := fs }, .flatMap (.pure .unit) (N.jNext o (listV [.fiber 1]) (listV [])))

/-- `cancelNext` on the empty cancel list. -/
def cn (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) : LS :=
  ({ fib := rootF rt, heap := H, fibers := fs }, .flatMap (.pure .unit) (N.cNext o (listV [])))

/-- The root at the drain term. -/
def dr (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) : LS :=
  ({ fib := rootF rt, heap := H, fibers := fs }, N.drIO o)

/-! ## The root after the child is done (frame `DFr`) -/

def j0D (o : Nat) (c : Fiber CM) : DFr CM → LS :=
  fun φ => ({ fib := rootF φ.rt, heap := φ.H, fibers := [φ.g, c] },
    .flatMap (.pure .unit) (N.jNext o (listV [.fiber 1]) (listV [.nat 0])))

def jnD (o : Nat) (c : Fiber CM) : DFr CM → LS := fun φ => N.jn o φ.rt φ.H [φ.g, c]

def cnD (o : Nat) (c : Fiber CM) : DFr CM → LS := fun φ => N.cn o φ.rt φ.H [φ.g, c]

/-- The root in the drain loop with the object cells `rs`. -/
def drL (o : Nat) (rs : List Val) (c : Fiber CM) : DFr CM → LS :=
  fun φ => N.dr o φ.rt { φ.H with refs := rs } [φ.g, c]

/-! ## The child -/

/-- The child entry as `start` makes it, with the callbacks that the root pushed since. -/
def childNew (o : Nat) (ss : List Val) (cbs : List (Nat × OutcomeCb)) : Fiber CM :=
  { id := 1, callbacks := cbs, resumeIO := some (N.sIO o ss), mask := {} }

/-- The child at a script boundary with the object cells `rs`. -/
def cBL (o : Nat) (rs : List Val) (s : List Val) : CFr CM → LS :=
  fun φ => ({ fib := childF φ.rt φ.cbs, heap := { φ.H with refs := rs }, fibers := φ.fs }, N.sIO o s)

/-- The end of the root's start: `joinNext` with the new child (script `ss`), cells `rs`. -/
def jStartL (o : Nat) (rt : ResumeTag) (g : Fiber CM) (ss : List Val) (rs : List Val) : LS :=
  N.j0 o rt g (N.childNew o ss []) { refs := rs, ready := [.fiber 1] }

theorem cBL_trC (o : Nat) (rs : List Val) (s : List Val) : TrC (N.cBL o rs s) :=
  ⟨fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩

end HN

/-! ## The harness record -/

/-- A one-child harness: its closure terms, its environment, and the steps of its fixed code
that the coupling proof takes one at a time. Field types are copies of the Queue lemmas
(`QueueFam3.*_M`, `*_D`, `QueueFamL.end_*_L`, `QueueFam2.rootWokenG_resume`) with the generic
families. -/
structure Harness where
  N : HN
  env : UserEnv
  /-- `joinNext` with the child not done (`QueueFam3.j0_jp1_M`). -/
  j0_jp1 : ∀ (o : Nat) (rt : ResumeTag) (g c : Fiber CM) (H : Heap), c.outcome = none →
    MStep {} cmm env (N.j0R o ⟨rt, g, c, H⟩) (N.jp1 o rt H [g, c])
  jp1_jp2 : ∀ (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)),
    MStep {} cmm env (N.jp1 o rt H fs) (N.jp2 o rt H fs)
  jp2_jp3 : ∀ (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)),
    MStep {} cmm env (N.jp2 o rt H fs) (N.jp3 o rt { H with conts := H.conts ++ [cell0] } fs H.conts.length)
  jp3_jp4 : ∀ (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) (ci : Nat),
    MStep {} cmm env (N.jp3 o rt H fs ci) (N.jp4 o rt H fs ci)
  jp4_jp5 : ∀ (o : Nat) (rt : ResumeTag) (H : Heap) (g c : Fiber CM) (ci : Nat), c.outcome = none →
    MStep {} cmm env (N.jp4 o rt H [g, c] ci)
      (N.jp5 o rt { H with handles := H.handles + 1 } [g, { c with callbacks := (H.handles, .join ci) :: c.callbacks }]
        ci H.handles)
  jp5_jp6 : ∀ (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) (ci hd : Nat),
    MStep {} cmm env (N.jp5 o rt H fs ci hd) (N.jp6 o rt H fs ci hd)
  jp6_jp7 : ∀ (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) (ci hd : Nat),
    MStep {} cmm env (N.jp6 o rt H fs ci hd) (N.jp7 o rt H fs ci hd)
  jp7_jp8 : ∀ (o : Nat) (rt : ResumeTag) (H : Heap) (fs : List (Fiber CM)) (ci hd : Nat),
    H.conts[ci]? = some cell0 → MStep {} cmm env (N.jp7 o rt H fs ci hd) (N.jp8 o rt H fs ci hd)
  /-- The child done before the join (`QueueFam3.j0_done_D`). -/
  j0_done_D : ∀ (o : Nat) (c : Fiber CM) (oc : Outcome),
    FChain {} cmm env (TrD { c with outcome := some oc }) (fun _ => True) (N.j0D o { c with outcome := some oc })
      (fun φ => N.jnD o { c with outcome := some oc } ⟨φ.rt, φ.g, hJoined φ.H oc.toVal⟩)
  jp4_done_D : ∀ (o ci : Nat) (c : Fiber CM) (oc : Outcome),
    FChain {} cmm env (TrD { c with outcome := some oc }) (fun _ => True)
      (fun φ => N.jp4 o φ.rt φ.H [φ.g, { c with outcome := some oc }] ci)
      (fun φ => N.jnD o { c with outcome := some oc } ⟨φ.rt, φ.g, hJoined φ.H oc.toVal⟩)
  jp7_res_D : ∀ (o ci hd : Nat) (c : Fiber CM),
    FChain {} cmm env (TrD c) (fun φ => φ.H.conts[ci]? = some cellRes) (fun φ => N.jp7 o φ.rt φ.H [φ.g, c] ci hd)
      (fun φ => N.jnD o c ⟨φ.rt, φ.g, hJoined φ.H (Val.ocSucceeded .unit)⟩)
  jn_cn_D : ∀ (o : Nat) (c : Fiber CM) (oc : Outcome),
    FChain {} cmm env (TrD { c with outcome := some oc }) (fun _ => True) (N.jnD o { c with outcome := some oc })
      (N.cnD o { c with outcome := some oc })
  cn_dr_D : ∀ (o : Nat) (c : Fiber CM),
    FChain {} cmm env (TrD c) (fun _ => True) (N.cnD o c) (fun φ => N.dr o φ.rt φ.H [φ.g, c])
  /-- The end of the script, no callback (`QueueFamL.end_none_L`). -/
  end_none : ∀ (o : Nat) (rs : List Val) (rt : ResumeTag) (fs : List (Fiber CM)) (H : Heap),
    MStep {} cmm env (N.cBL o rs [] ⟨rt, [], fs, H⟩) (doneL rs H fs)
  /-- The end of the script, the join cell `initial` (`QueueFamL.end_init_L`). -/
  end_init : ∀ (o : Nat) (rs : List Val) (hd j : Nat) (rt : ResumeTag) (fs : List (Fiber CM)) (H : Heap),
    H.conts[j]? = some cellInit →
    MStep {} cmm env (N.cBL o rs [] ⟨rt, [(hd + 1, .join j)], fs, H⟩)
      (doneL rs { H with trace := trJoin H j, conts := H.conts.set j cellRes } fs)
  /-- The end of the script, the root waits (`QueueFamL.end_wait_L`). -/
  end_wait : ∀ (o o' : Nat) (rs : List Val) (hd j hd' : Nat) (rt rt' : ResumeTag) (c : Fiber CM) (H : Heap),
    H.conts[j]? = some cellWait →
    MStep {} cmm env (N.cBL o rs [] ⟨rt, [(hd + 1, .join j)], [N.rootWaitG o' rt' j hd', c], H⟩)
      (doneL rs { H with trace := trJoin H j, conts := H.conts.set j cellRes, ready := H.ready ++ [.fiber 0] }
        [N.rootWokenG o' rt' j hd' (Val.ocSucceeded .unit), c])
  /-- `run()` of the woken root (`QueueFam2.rootWokenG_resume`). -/
  woken_resume : ∀ (o : Nat) (rt : ResumeTag) (ci hd : Nat) (a : Val) (H : Heap) (fs : List (Fiber CM)),
    resume {} cmm env { fib := N.rootWokenG o rt ci hd a, heap := H, fibers := fs } =
      .continue ⟨(N.jn o .asyncContinueSuccessfulR (hJoined H a) fs).1,
        (N.jn o .asyncContinueSuccessfulR (hJoined H a) fs).2, 512, 1024, false⟩

/-! ## Generic facts (no field needed) -/

/-- `run()` of the new child entry (`execR`) at any frame whose cells are `rs`
(`QueueFamL.childNew_resume_L`, any environment). -/
theorem childNew_resume (N : HN) (env : UserEnv) (o : Nat) (ss : List Val) (cbs : List (Nat × OutcomeCb))
    (H : Heap) (fs : List (Fiber CM)) (rs : List Val) (hr : H.refs = rs) :
    resume {} cmm env { fib := N.childNew o ss cbs, heap := H, fibers := fs } =
      .continue ⟨(N.cBL o rs ss ⟨.execR, cbs, fs, H⟩).1, (N.cBL o rs ss ⟨.execR, cbs, fs, H⟩).2, 512, 1024, false⟩ := by
  have e : H = { H with refs := rs } := by cases H; simp_all
  rw [e]
  rfl

/-- `run()` of the root entry of `Sched.init` (`QueueSegs.init_resume`, any environment). -/
theorem init_resume (env : UserEnv) (io : IO) :
    resume {} cmm env
      { fib := Fiber.new cmm 0 .unit 0 io (some .root), heap := { refs := [], ready := [] },
        fibers := [Fiber.new cmm 0 .unit 0 io (some .root)] } =
      .continue ⟨(QueueSegs.rootStart .execR (Fiber.new cmm 0 .unit 0 io (some .root)) io).1, io,
        512, 1024, false⟩ := rfl

end CatsEffectInLean.Proofs.Phase8.OneChildHarness
