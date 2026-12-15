import CatsEffectInLean.Props.Phase8.IOLocalThrow
import CatsEffectInLean.Model.WellFormed

/-!
# CE-0144: an exception of the function of `IOLocal#update` / `modify` leaves the run loop

## Refutation (`updateErrorValue_refuted`, `modifyErrorValue_refuted`)

Input: default `d = 3`, user code id `2` is `l => l.update(f)` (resp. `l.modify(f)`), user
function id `4` is `f = _ => throw e` with the non-fatal error `e = UserError(5)`. Schedule: FIFO
(the empty pick list; one fiber, so every schedule is the same).

1. `IOLocal(3)`: the `Delay` thunk makes the object (`IOLocal.scala:285`).
2. `k`: returns `l.update(f)`, one `IO.Local` (`IOLocal.scala:170-171`).
3. The run loop applies the `Local` function to the fiber's state with no `try`
   (`IOFiber.scala:1058-1063`); the function calls `f(3)`, which throws `e`.
4. The exception leaves the run loop: the model stops `uncaught e` (`Model/Sched.lean`, `after`).

The statement says `Errored(e)`. All hypotheses hold (`w_henv`, `w_opk`, `w_f`).

On the real library (`reproducers/CE-0144/Repro.scala`): `WorkerThread` catches the exception of
`fiber.run()`, reports it and drops the fiber; `attempt`, `guarantee` and `timeout` around the
operation never complete (the fiber has no outcome).

## The statement is not hollow

* Fixed twin (`fixedOp`): `update(f) = get.map(f).flatMap(set)` and
  `modify(f) = get.map(f).flatMap { case (a2, b) => set(a2).as(b) }`. The state is fiber-local,
  so this is the same operation; `map` runs `f` inside the run loop's `try`. On the input above it
  ends `Errored(e)`, and with a returning `f` it ends with the same result as the mirror
  (`fixed_*_run`, `mirror_*_ret_run`).
* Wrong functions (`wrong_*`): an `update` that always raises an error, never calls `f`, always
  throws a fatal error, or always cancels does not meet the statement (each is refuted on one
  input of the same shape).
-/

namespace CatsEffectInLean.Proofs.Phase8.IOLocalThrow

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Props.Phase8.IOLocalThrow

/-- An illegal call (never reached in these runs). -/
def bad : UserResult := { out := .throw { code := 999999, kind := .fatal } }

/-! ## Fixed-twin closures (not Cats Effect code; namespace `IOLocal.ns`, tags 20-22, which
`IOLocal.LL.ofFields` does not decode) -/

/-- The continuations of the fixed twin. -/
inductive FK where
  /-- `a2 => l.set(a2)`. -/
  | setK (r : Nat) (d : Val)
  /-- `{ case (a2, b) => l.set(a2).as(b) }`. -/
  | modK (r : Nat) (d : Val)
  /-- `_ => IO.pure(b)`. -/
  | constK (b : Val)
  deriving DecidableEq, Repr

def FK.toVal : FK → Val
  | .setK r d => cloVal IOLocal.ns 20 [.ref r, d]
  | .modK r d => cloVal IOLocal.ns 21 [.ref r, d]
  | .constK b => cloVal IOLocal.ns 22 [b]

def FK.ofFields : Nat → List Val → Option FK
  | 20, [.ref r, d] => some (.setK r d)
  | 21, [.ref r, d] => some (.modK r d)
  | 22, [b] => some (.constK b)
  | _, _ => none

def FK.fn (l : FK) : Fn := .user (2 * valToNat l.toVal + 1)

def FK.ofId? (id : Nat) : Option FK :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (k, tag, fs) => if k == IOLocal.ns then FK.ofFields tag fs else none
    | none => none
  else none

def FK.call : FK → Val → UserResult
  | .setK r d, a2 => { out := .prog (.local (IOLocal.LL.setF r d a2).fn) }
  | .modK r d, .pair a2 b => { out := .prog (.flatMap (.local (IOLocal.LL.setF r d a2).fn) (FK.constK b).fn) }
  | .constK b, _ => { out := .prog (.pure b) }
  | _, _ => bad

/-- The fixed twin of the operations: `update` and `modify` run `f` in `map` (inside the run loop's
`try`); the other operations are the mirror. -/
def fixedOp (i r : Nat) (d x : Val) : IO :=
  match i, x with
  | 3, .fn f => .flatMap (.map (.local (IOLocal.LL.getF r d).fn) (.user f)) (FK.setK r d).fn
  | 4, .fn f => .flatMap (.map (.local (IOLocal.LL.getF r d).fn) (.user f)) (FK.modK r d).fn
  | _, _ => IOLocal.opIO i r d x

/-! ## Witness environments -/

/-- User code by `id / 2`: `1` is `k = l => op(i, l, f)` with `f` = id `4`; `2` is `f`, with output
`fOut`; every other even id throws error `0`. -/
def uR (op : Nat → Nat → Val → Val → IO) (i : Nat) (fOut : UserOut) : Nat → Val → UserResult
  | 1, .fn a =>
    match IOLocal.objOf? a with
    | some (r, d) => { out := .prog (op i r d (.fn 4)) }
    | none => bad
  | 2, _ => { out := fOut }
  | _, _ => { out := .throw { code := 0 } }

/-- The user part, as the `IOLocal` closures see it (`userCall`). -/
def uPart (op : Nat → Nat → Val → Val → IO) (i : Nat) (fOut : UserOut) (id : Nat) (a : Val) (_ : View) :
    UserResult :=
  if id % 2 = 0 then uR op i fOut (id / 2) a else IOLocal.illTyped

def disp (op : Nat → Nat → Val → Val → IO) (i : Nat) (fOut : UserOut) (id : Nat) (a : Val) (v : View) :
    UserResult :=
  match IOLocal.LL.ofId? id with
  | some l => IOLocal.call (uPart op i fOut) l a v
  | none =>
    match FK.ofId? id with
    | some l => FK.call l a
    | none => if id % 2 = 0 then uR op i fOut (id / 2) a else bad

def wEnv (op : Nat → Nat → Val → Val → IO) (i : Nat) (fOut : UserOut) : UserEnv where
  call id a refs := disp op i fOut id a { refs }
  callV := disp op i fOut

theorem ll_ofId (l : IOLocal.LL) : IOLocal.LL.ofId? l.id = some l := by
  have hc := WF.cloOfId_libFn l.toVal
  cases l <;> simp_all [IOLocal.LL.ofId?, IOLocal.LL.id, isLibId, IOLocal.LL.toVal, ofCloVal_cloVal,
    IOLocal.LL.ofFields] <;> omega

theorem ll_even (id : Nat) (hid : id % 2 = 0) : IOLocal.LL.ofId? id = none := by
  simp [IOLocal.LL.ofId?, isLibId, hid]

theorem fk_even (id : Nat) (hid : id % 2 = 0) : FK.ofId? id = none := by
  simp [FK.ofId?, isLibId, hid]

theorem w_even (op : Nat → Nat → Val → Val → IO) (i : Nat) (fOut : UserOut) (id : Nat)
    (hid : id % 2 = 0) (a : Val) (v : View) : (wEnv op i fOut).callV id a v = uR op i fOut (id / 2) a := by
  show disp op i fOut id a v = _
  simp [disp, ll_even id hid, fk_even id hid, hid]

theorem w_henv (op : Nat → Nat → Val → Val → IO) (i : Nat) (fOut : UserOut) : HEnv (wEnv op i fOut) := by
  intro l arg v
  show disp op i fOut l.id arg v = _
  have hu : uPart op i fOut = userCall (wEnv op i fOut) := by
    funext id a w
    by_cases hid : id % 2 = 0
    · simp [uPart, userCall, hid, w_even op i fOut id hid]
    · simp [uPart, userCall, hid]
  simp [disp, ll_ofId, hu]

/-- Stated for a variable id: with the concrete id `(LL.obj r d).id`, the kernel unfolds the
closure codec and times out (deterministic timeout). -/
theorem objOf_of {a r : Nat} {d : Val} (h : IOLocal.LL.ofId? a = some (.obj r d)) :
    IOLocal.objOf? a = some (r, d) := by
  unfold IOLocal.objOf?
  rw [h]

theorem objOf_obj (r : Nat) (d : Val) : IOLocal.objOf? (IOLocal.LL.obj r d).id = some (r, d) :=
  objOf_of (ll_ofId _)

theorem uR_k (op : Nat → Nat → Val → Val → IO) (i : Nat) (fOut : UserOut) {a r : Nat} {d : Val}
    (h : IOLocal.objOf? a = some (r, d)) : uR op i fOut 1 (.fn a) = { out := .prog (op i r d (.fn 4)) } := by
  simp only [uR, h]

theorem w_opk (op : Nat → Nat → Val → Val → IO) (i : Nat) (fOut : UserOut) (d : Val) :
    OpK op (wEnv op i fOut) i 2 d 4 := by
  intro r v
  rw [w_even op i fOut 2 rfl]
  exact uR_k op i fOut (objOf_obj r d)

theorem w_f (op : Nat → Nat → Val → Val → IO) (i : Nat) (fOut : UserOut) (d : Val) (v : View) :
    (wEnv op i fOut).callV 4 d v = { out := fOut } := by
  rw [w_even op i fOut 4 rfl]; rfl

/-- A refutation from one run: if the run with `f` throwing the non-fatal `e` does not end
`Errored(e)`, the statement fails. -/
theorem refute_throw (op : Nat → Nat → Val → Val → IO) (i : Nat) (res : Val → Option Val) (e : Err)
    (he : e.isNonFatal = true) (d : Val) (fuel : Nat) (o : Obs)
    (hrun : runObs {} counterMaskModel (wEnv op i (.throw e)) fuel [] (root d 2) = some o)
    (hne : o.summary ≠ .done (.errored e)) : ¬ ErrorValueWith op i res := by
  intro h
  exact hne ((h (wEnv op i (.throw e)) 2 4 d o (w_henv _ _ _) rfl rfl (w_opk _ _ _ d)
    ⟨fuel, [], by simp, hrun⟩).2 e he (w_f _ _ _ d))

/-- A refutation from one run: if the run with `f` returning `w` does not end `Succeeded(b)`
(`res w = some b`), the statement fails. -/
theorem refute_ret (op : Nat → Nat → Val → Val → IO) (i : Nat) (res : Val → Option Val) (w b : Val)
    (hb : res w = some b) (d : Val) (fuel : Nat) (o : Obs)
    (hrun : runObs {} counterMaskModel (wEnv op i (.ret w)) fuel [] (root d 2) = some o)
    (hne : o.summary ≠ .done (.succeeded b)) : ¬ ErrorValueWith op i res := by
  intro h
  exact hne ((h (wEnv op i (.ret w)) 2 4 d o (w_henv _ _ _) rfl rfl (w_opk _ _ _ d)
    ⟨fuel, [], by simp, hrun⟩).1 w b hb (w_f _ _ _ d))

/-! ## The refutations -/

/-- The error of `f`: `UserError(5)`. -/
def e5 : Err := { code := 5 }

/-- The observation of the counterexample: the exception leaves the run loop. The `Ref` cell is the
identity of the `IOLocal` object (module doc of `Model/IOLocal.lean`). -/
def uncObs : Obs := { summary := .uncaught e5, out := [], refs := [.unit], reports := [] }

theorem update_throw_run :
    runObs {} counterMaskModel (wEnv IOLocal.opIO 3 (.throw e5)) 100 [] (root (.nat 3) 2) = some uncObs := by
  decide +kernel

theorem modify_throw_run :
    runObs {} counterMaskModel (wEnv IOLocal.opIO 4 (.throw e5)) 100 [] (root (.nat 3) 2) = some uncObs := by
  decide +kernel

/-- **CE-0144** (`update`). -/
theorem updateErrorValue_refuted : ¬ updateErrorValue :=
  refute_throw _ _ _ e5 rfl (.nat 3) 100 uncObs update_throw_run (by simp [uncObs])

/-- **CE-0144** (`modify`). -/
theorem modifyErrorValue_refuted : ¬ modifyErrorValue :=
  refute_throw _ _ _ e5 rfl (.nat 3) 100 uncObs modify_throw_run (by simp [uncObs])

/-! ## The returning case: the mirror meets it on this input -/

def okObs (b : Val) : Obs := { summary := .done (.succeeded b), out := [], refs := [.unit], reports := [] }

theorem mirror_update_ret_run :
    runObs {} counterMaskModel (wEnv IOLocal.opIO 3 (.ret (.nat 7))) 100 [] (root (.nat 3) 2)
      = some (okObs .unit) := by
  decide +kernel

theorem mirror_modify_ret_run :
    runObs {} counterMaskModel (wEnv IOLocal.opIO 4 (.ret (.pair (.nat 7) (.nat 8)))) 100 []
      (root (.nat 3) 2) = some (okObs (.nat 8)) := by
  decide +kernel

/-! ## Fixed twin: both cases on this input -/

def errObs : Obs := { summary := .done (.errored e5), out := [], refs := [.unit], reports := [] }

theorem fixed_update_throw_run :
    runObs {} counterMaskModel (wEnv fixedOp 3 (.throw e5)) 100 [] (root (.nat 3) 2) = some errObs := by
  decide +kernel

theorem fixed_modify_throw_run :
    runObs {} counterMaskModel (wEnv fixedOp 4 (.throw e5)) 100 [] (root (.nat 3) 2) = some errObs := by
  decide +kernel

theorem fixed_update_ret_run :
    runObs {} counterMaskModel (wEnv fixedOp 3 (.ret (.nat 7))) 100 [] (root (.nat 3) 2)
      = some (okObs .unit) := by
  decide +kernel

theorem fixed_modify_ret_run :
    runObs {} counterMaskModel (wEnv fixedOp 4 (.ret (.pair (.nat 7) (.nat 8)))) 100 []
      (root (.nat 3) 2) = some (okObs (.nat 8)) := by
  decide +kernel

/-! ## Wrong functions: the statement rejects each -/

/-- `update` that always raises error `77`. -/
def errOp (i r : Nat) (d x : Val) : IO := if i = 3 then .error { code := 77 } else IOLocal.opIO i r d x
/-- `update` that never calls `f` (`l.set(l.get)`, here `IO.unit`). -/
def skipOp (i r : Nat) (d x : Val) : IO := if i = 3 then .pure .unit else IOLocal.opIO i r d x
/-- `update` that always throws a fatal error. -/
def fatalOp (i r : Nat) (d x : Val) : IO :=
  if i = 3 then .error { code := 78, kind := .fatal } else IOLocal.opIO i r d x
/-- `update` that always cancels. -/
def cancelOp (i r : Nat) (d x : Val) : IO := if i = 3 then .canceled else IOLocal.opIO i r d x

theorem wrong_err : ¬ ErrorValueWith errOp 3 updRes := by
  refine refute_ret _ _ _ (.nat 7) .unit rfl (.nat 3) 100
    { summary := .done (.errored { code := 77 }), out := [], refs := [.unit], reports := [] } ?_ (by simp)
  decide +kernel

theorem wrong_skip : ¬ ErrorValueWith skipOp 3 updRes := by
  refine refute_throw _ _ _ e5 rfl (.nat 3) 100 (okObs .unit) ?_ (by simp [okObs, e5])
  decide +kernel

theorem wrong_fatal : ¬ ErrorValueWith fatalOp 3 updRes := by
  refine refute_ret _ _ _ (.nat 7) .unit rfl (.nat 3) 100
    { summary := .fatal { code := 78, kind := .fatal }, out := [], refs := [.unit], reports := [] } ?_
    (by simp)
  decide +kernel

theorem wrong_cancel : ¬ ErrorValueWith cancelOp 3 updRes := by
  refine refute_ret _ _ _ (.nat 7) .unit rfl (.nat 3) 100
    { summary := .done .canceled, out := [], refs := [.unit], reports := [] } ?_ (by simp)
  decide +kernel

end CatsEffectInLean.Proofs.Phase8.IOLocalThrow
