import CatsEffectInLean.Props.Phase8.ResourceThrow
import CatsEffectInLean.Model.ResourceFixed

/-!
# CE-0145: `allocated` does not release when the `flatMap` function after a `make` throws

## Refutation (`allocatedReleasesOnError_refuted`)

Input (`wR`, `wRes`): `Resource.make(IO.pure(1))(_ => IO.delay(emit 101))` (acquire `0`, release
builder `0`, user function `3` emits `101`), then `flatMap` function `4`, which throws the
non-fatal `e = UserError(5)`. Root: `allocated` (the mirror, `allocatedIO`). Schedule: FIFO (the
empty pick list; one fiber, so every schedule is the same).

1. `allocated` = `uncancelable(poll => poll(allocatedCase).map { ... })`
   (`Resource.scala:550-552`); `allocatedCase` = `loop(Bind(Allocate(make), f), Nil, _ => F.unit)`:
   the `Bind` pushes the frame `f`, the `Allocate` gives
   `F.uncancelable(poll => resource(poll) flatMap { case (b, rel) => ... })`
   (`Resource.scala:485-513`).
2. The acquire gives `b = 1`, `rel = _ => release(1)`.
3. The `flatMap` lambda (`Clo.allocK`): `Frame(head = f, tail = Nil)`, so it evaluates
   `poll(continue(head(b), tail, rel2))` (`Resource.scala:507`): `head(1)` throws `e` before
   `.onCancel(rel(...))` and `.onError { ... rel(...) ... }` (`:508-510`) exist.
4. The run loop makes `e` the error of that `flatMap`; no handler calls `rel`. The run ends
   `Errored(e)` with no output: the release never ran.

The statement says `Errored(e)` and output `[101]`. All hypotheses hold (`w_acq`, `w_emit`, the
`bind` result by `rfl`).

On the real library (`reproducers/CE-0145/Repro.scala`, v3.7.1 and series/3.x): `allocated`,
`map` + `allocated`, `Resource#attempt` and `Hotswap#swap` give `Left(Boom)` and the release flag
stays `false`; `use_` and `flatMap(_ => Resource.raiseError(..))` release.

## The statement is not hollow

* Mirror, returning case (`mirror_ret_run`): `f(1) = Resource.pure(7)` gives `Succeeded((7, _))`
  and no output (no release yet), as case 1 says.
* Fixed twin (`fixedEnv`, `fixedRoot`): `allocated` with the `allocatedCase` of upstream PR #4630
  (`Model/ResourceFixed.lean`, `allocatedCaseFixed`; `series/3.7.x` commit `2f94201`). There
  `continue(head(b), ...)` runs inside the `flatMap` lambda of `poll(F.unit) >> ...`
  (`FClo.thenK`), under `.onError`. On the same input it ends `Errored(e)` with output `[101]`
  (`fixed_throw_run`), and with the returning `f` it ends `Succeeded((7, _))` with no output
  (`fixed_ret_run`). The twin's `allocated` keeps `fin` as the second component (it does not
  build `fin(ExitCase.Succeeded)`); the statement does not look at the second component. The
  real `series/3.7.x` snapshot prints `NOT REPRODUCED CE-0145`.
* Wrong functions (`wrong_*`): an `allocated` that always raises an error, always cancels, or
  never calls the `flatMap` function does not meet the statement (each refuted on the witness
  input). "Never run finalizers" is the v3.7.1 refutation itself.
-/

namespace CatsEffectInLean.Proofs.Phase8.ResourceThrow

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Model.Resource
open CatsEffectInLean.Model.ResourceUse
open CatsEffectInLean.Model.ResourceFixed
open CatsEffectInLean.Props.Phase8.ResourceThrow

/-- An illegal call (never reached in these runs). -/
def bad : UserResult := { out := .throw { code := 999999, kind := .fatal } }

/-! ## Witness -/

/-- The error of the `flatMap` function: `UserError(5)`. -/
def e5 : Err := { code := 5 }

/-- The witness user code: function `3` emits `101` (the release); `flatMap` function `4` gives
`bo`; acquire `IO.pure(1)`; release builder `_ => IO.delay(3)`. -/
def wR (bo : Except Err Res) : REnv where
  user := { call := fun k _ _ =>
    if k == 3 then { effects := [.emit (.nat 101)], out := .ret .unit } else { out := .throw { code := 0 } } }
  bind := fun k _ => if k == 4 then bo else .error { code := 0 }
  acquire := fun _ => .pure (.nat 1)
  release := fun _ _ => .ok (.delay (uid 3))

/-- `Resource.make(acquire 0)(release 0).flatMap(4)`. -/
def wRes : Res := (Res.make 0 0).flatMap 4

theorem w_acq (bo : Except Err Res) : (wR bo).acquire 0 = .pure (.nat 1) := rfl

theorem w_emit (bo : Except Err Res) : EmitRelease (wR bo) 0 (.nat 1) 3 101 :=
  ⟨rfl, fun _ _ => rfl⟩

/-- A refutation from one run: if the run with the throwing `flatMap` function does not end
`Errored(e)` with output `[101]`, the statement fails. -/
theorem refute_throw (envOf : REnv → Res → UserEnv) (rootOf : Res → IO) (e : Err)
    (he : e.isNonFatal = true) (fuel : Nat) (o : Obs)
    (hrun : runObs {} counterMaskModel (envOf (wR (.error e)) wRes) fuel [] (rootOf wRes) = some o)
    (hne : ¬ (o.summary = .done (.errored e) ∧ o.out = [.nat 101])) :
    ¬ ReleaseOnErrorWith envOf rootOf := by
  intro h
  exact hne ((h (wR (.error e)) 0 0 4 3 101 (.nat 1) o (w_acq _) (w_emit _)
    ⟨fuel, [], by simp, hrun⟩).2 e he rfl)

/-- A refutation from one run: if the run with the `flatMap` function that returns
`Resource.pure(w)` does not end `Succeeded((w, _))` with no output, the statement fails. -/
theorem refute_ret (envOf : REnv → Res → UserEnv) (rootOf : Res → IO) (w : Val) (fuel : Nat) (o : Obs)
    (hrun : runObs {} counterMaskModel (envOf (wR (.ok (.pure w))) wRes) fuel [] (rootOf wRes) = some o)
    (hne : ¬ ((∃ fin, o.summary = .done (.succeeded (.pair w fin))) ∧ o.out = [])) :
    ¬ ReleaseOnErrorWith envOf rootOf := by
  intro h
  exact hne ((h (wR (.ok (.pure w))) 0 0 4 3 101 (.nat 1) o (w_acq _) (w_emit _)
    ⟨fuel, [], by simp, hrun⟩).1 w rfl)

/-! ## The refutation -/

/-- The observation of the counterexample: `Errored(e)`, no output (the release never ran). -/
def leakObs : Obs := { summary := .done (.errored e5), out := [], refs := [], reports := [] }

theorem mirror_throw_run :
    runObs {} counterMaskModel (mirrorEnv (wR (.error e5)) wRes) 100 [] (mirrorRoot wRes) = some leakObs := by
  decide +kernel

/-- **CE-0145**. -/
theorem allocatedReleasesOnError_refuted : ¬ allocatedReleasesOnError :=
  refute_throw _ _ e5 rfl 100 leakObs mirror_throw_run (by simp [leakObs])

/-! ## The returning case: the mirror meets it on this input -/

/-- Case 1 as a check: `Succeeded((w, _))` and no output. -/
def okCheck (w : Val) : Option Obs → Bool
  | some o =>
    (match o.summary with
     | .done (.succeeded (.pair w' _)) => w' == w
     | _ => false) && o.out.isEmpty
  | none => false

/-- Case 2 as a check: `Errored(e)` and output `[101]`. -/
def relCheck (e : Err) : Option Obs → Bool
  | some o => o.summary == .done (.errored e) && o.out == [.nat 101]
  | none => false

theorem mirror_ret_run :
    okCheck (.nat 7) (runObs {} counterMaskModel (mirrorEnv (wR (.ok (.pure (.nat 7)))) wRes) 100 []
      (mirrorRoot wRes)) = true := by
  decide +kernel

/-! ## Fixed twin (not Cats Effect code; closures of namespace 160) -/

/-- The lambdas of the twin's `allocated`. -/
inductive AX where
  /-- `poll => poll(allocatedCaseFixed).map(k)`. -/
  | body
  /-- `{ case (b, fin) => (b, fin) }`. -/
  | k
  deriving DecidableEq, Repr

def AX.toVal : AX → Val
  | .body => cloVal 160 0 []
  | .k => cloVal 160 1 []

def AX.ofFields : Nat → List Val → Option AX
  | 0, [] => some .body
  | 1, [] => some .k
  | _, _ => none

def AX.fn (l : AX) : Fn := .user (2 * valToNat l.toVal + 1)

def AX.ofId? (id : Nat) : Option AX :=
  if isLibId id then
    match (cloOfId id).bind ofCloVal with
    | some (n, tag, fs) => if n == 160 then AX.ofFields tag fs else none
    | none => none
  else none

def AX.call : AX → Val → UserResult
  | .body, .poll m s => { out := .prog (.map (IO.applyPoll (allocatedCaseFixed 0) m s) AX.k.fn) }
  | .k, .pair b fin => { out := .ret (.pair b fin) }
  | _, _ => bad

/-- The twin's environment: its own lambdas, then the PR #4630 closures (`FEnv`, resource `0` is
`res`), then the v3.7.1 closures and user code. -/
def fixedDisp (r : REnv) (res : Res) (id : Nat) (a : Val) (v : View) : UserResult :=
  match AX.ofId? id with
  | some l => AX.call l a
  | none => ({ base := r, res := fun _ => res } : FEnv).callV id a v

def fixedEnv (r : REnv) (res : Res) : UserEnv where
  call id a refs := fixedDisp r res id a { refs }
  callV := fixedDisp r res

/-- The twin's `allocated`: `uncancelable(poll => poll(allocatedCaseFixed).map(...))`. -/
def fixedRoot (_ : Res) : IO := .uncancelable AX.body.fn

theorem fixed_throw_run :
    relCheck e5 (runObs {} counterMaskModel (fixedEnv (wR (.error e5)) wRes) 100 [] (fixedRoot wRes)) = true := by
  decide +kernel

theorem fixed_ret_run :
    okCheck (.nat 7) (runObs {} counterMaskModel (fixedEnv (wR (.ok (.pure (.nat 7)))) wRes) 100 []
      (fixedRoot wRes)) = true := by
  decide +kernel

/-! ## Wrong functions: the statement rejects each -/

/-- An `allocated` that always raises error `77`. -/
def errRoot (_ : Res) : IO := .error { code := 77 }
/-- An `allocated` that always cancels. -/
def cancelRoot (_ : Res) : IO := .canceled
/-- An `allocated` that never calls the `flatMap` function (it allocates only the source). -/
def stripBind : Res → Res
  | .bind s _ => s
  | x => x
def skipEnv (r : REnv) (res : Res) : UserEnv := mirrorEnv r (stripBind res)

theorem wrong_err : ¬ ReleaseOnErrorWith mirrorEnv errRoot := by
  refine refute_ret _ _ (.nat 7) 100
    { summary := .done (.errored { code := 77 }), out := [], refs := [], reports := [] } ?_ (by simp)
  decide +kernel

theorem wrong_cancel : ¬ ReleaseOnErrorWith mirrorEnv cancelRoot := by
  refine refute_ret _ _ (.nat 7) 100
    { summary := .done .canceled, out := [], refs := [], reports := [] } ?_ (by simp)
  decide +kernel

/-- The skipping `allocated` succeeds with the source's value `1` on the throwing input. -/
theorem wrong_skip : ¬ ReleaseOnErrorWith skipEnv mirrorRoot := by
  intro h
  have hs : ∀ o, runObs {} counterMaskModel (skipEnv (wR (.error e5)) wRes) 100 [] (mirrorRoot wRes) = some o →
      o.summary ≠ .done (.errored e5) := by
    intro o ho
    have hb : (match runObs {} counterMaskModel (skipEnv (wR (.error e5)) wRes) 100 [] (mirrorRoot wRes) with
        | some o => o.summary != .done (.errored e5)
        | none => false) = true := by decide +kernel
    rw [ho] at hb
    simpa using hb
  have hsome : (runObs {} counterMaskModel (skipEnv (wR (.error e5)) wRes) 100 [] (mirrorRoot wRes)).isSome = true := by
    decide +kernel
  obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hsome
  exact refute_throw _ _ e5 rfl 100 o ho (fun ⟨h1, _⟩ => hs o ho h1) h

end CatsEffectInLean.Proofs.Phase8.ResourceThrow
