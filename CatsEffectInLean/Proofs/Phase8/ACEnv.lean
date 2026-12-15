import CatsEffectInLean.Props.Phase7.AtomicCell
import CatsEffectInLean.Proofs.Phase8.SeqEnv

/-!
# The environment of the sequential `AtomicCell` harness, for symbolic runs (track P3)

`envB = AtomicCell.env behavedU` (`Props/Phase7/AtomicCell.lean`) dispatches a closure id with
`AtomicCell.dispatch.go behavedU 8`: one level of decoding per fuel unit (`AtomicCell`,
`Semaphore`, `Mutex`, `Bracket` closures, then the harness closures `HS`, `SQ` and the behaviours
`BH`). As `SeqEnv` for the `Mutex` harness, the symbolic runs keep this family abstract and rewrite
each call with one of three lemmas:

* `go_succP`: one level for an id without a decoded form (the decoders of the inner `Mutex` and
  `Bracket` calls as parameters, `MP.callP`, `BP.callP`);
* `go_libP`: an id `2 * valToNat V + 1` (a library closure with captured value `V`);
* `go_userP`: an id `2 * valToNat V` (a behaviour closure `BH` with captured value `V`).

Each copy is proven equal to the mirrored dispatcher (`go_succP`, `go_libP`, `go_userP`), so the
copies are not a second model.
-/

namespace CatsEffectInLean.Proofs.Phase8.ACEnv

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.AtomicCell
open CatsEffectInLean.Proofs.Phase8.SeqEnv
open CatsEffectInLean.Std.AtomicCell (AL)

/-- The user environment of statement 1. -/
abbrev u : UserEnv := behavedU

theorem envB_eq : envB = envOfG (CatsEffectInLean.Std.AtomicCell.dispatch.go behavedU) := rfl

/-- One level of `AtomicCell.dispatch.go u`, with `uc` for the inner calls and the decoders of the
inner `Mutex` and `Bracket` calls as parameters. -/
def goStepP (u : UserEnv) (decM : Nat → Option Mutex.ML) (decB : Nat → Option Bracket.BLam)
    (uc : Nat → Val → View → UserResult) (id : Nat) (arg : Val) (v : View) : UserResult :=
  match AL.ofId? id with
  | some l => CatsEffectInLean.Std.AtomicCell.call uc l arg v
  | none =>
    match Model.Semaphore.SL.ofId? id with
    | some l => Model.Semaphore.call uc l arg v
    | none =>
      match Mutex.ML.ofId? id with
      | some l => MP.callP decM l arg v
      | none =>
        match Bracket.BLam.ofId? id with
        | some l => BP.callP decB uc (fun _ => .error CatsEffectInLean.Std.AtomicCell.illErr) l arg v
        | none => u.callV id arg v

theorem go_succP (k : Nat) (id : Nat) :
    CatsEffectInLean.Std.AtomicCell.dispatch.go behavedU (k + 1) id =
      goStepP behavedU Mutex.ML.ofId? Bracket.BLam.ofId? (CatsEffectInLean.Std.AtomicCell.dispatch.go behavedU k) id := by
  funext arg v
  simp only [goStepP, MP.callP_eq, BP.callP_eq]
  rfl

/-- The `AtomicCell` closure with closure value `V`. -/
def alAt (V : Val) : Option AL :=
  match cloAt V with
  | some (k, tag, fs) => if k == CatsEffectInLean.Std.AtomicCell.ns then AL.ofFields tag fs else none
  | none => none

/-- The `Semaphore` closure with closure value `V`. -/
def slAt (V : Val) : Option Model.Semaphore.SL :=
  match cloAt V with
  | some (k, tag, fs) => if k == Model.Semaphore.ns then Model.Semaphore.SL.ofFields tag fs else none
  | none => none

/-- The harness closure `HS` with closure value `V`. -/
def hsAt (V : Val) : Option HS :=
  match cloAt V with
  | some (k, tag, fs) => if k == hns then HS.ofFields tag fs else none
  | none => none

/-- The harness closure `SQ` with closure value `V`. -/
def sqAt (V : Val) : Option SQ :=
  match cloAt V with
  | some (k, 0, [ops]) => if k == sns then some (.go ops) else none
  | some (k, 1, [.fn c, rest]) => if k == sns then some (.record c rest) else none
  | _ => none

/-- The behaviour `BH` with closure value `V`. -/
def bhAt (V : Val) : Option BH :=
  match cloAt V with
  | some (k, tag, fs) => if k == bns then BH.ofFields tag fs else none
  | none => none

/-- `goStepP` at the library closure with closure value `V`, decoded. -/
def goAtP (decM : Nat → Option Mutex.ML) (decB : Nat → Option Bracket.BLam)
    (uc : Nat → Val → View → UserResult) (V : Val) (arg : Val) (v : View) : UserResult :=
  match alAt V with
  | some l => CatsEffectInLean.Std.AtomicCell.call uc l arg v
  | none =>
    match slAt V with
    | some l => Model.Semaphore.call uc l arg v
    | none =>
      match mlAt V with
      | some l => MP.callP decM l arg v
      | none =>
        match blamAt V with
        | some l => BP.callP decB uc (fun _ => .error CatsEffectInLean.Std.AtomicCell.illErr) l arg v
        | none =>
          match hsAt V with
          | some h => h.call arg v
          | none =>
            match sqAt V with
            | some h => h.call arg
            | none => { out := .throw hErr }

/-- `goStepP` at the user closure (a behaviour) with closure value `V`, decoded. -/
def goUserP (_decM : Nat → Option Mutex.ML) (_decB : Nat → Option Bracket.BLam)
    (_uc : Nat → Val → View → UserResult) (V : Val) (arg : Val) (_v : View) : UserResult :=
  match bhAt V with
  | some h => h.call arg
  | none => { out := .throw hErr }

theorem isLibId_lib (c : Val) : isLibId (2 * valToNat c + 1) = true := by
  simp [isLibId, Nat.add_mod]

theorem isLibId_user (n : Nat) : isLibId (2 * n) = false := by
  simp [isLibId]

theorem even_lib (n : Nat) : ((2 * n + 1) % 2 == 0) = false := by
  simp [Nat.add_mod]

theorem even_user (n : Nat) : ((2 * n) % 2 == 0) = true := by
  simp

theorem go_libP (k : Nat) (V : Val) :
    CatsEffectInLean.Std.AtomicCell.dispatch.go behavedU (k + 1) (2 * valToNat V + 1) =
      goAtP Mutex.ML.ofId? Bracket.BLam.ofId? (CatsEffectInLean.Std.AtomicCell.dispatch.go behavedU k) V := by
  rw [go_succP]
  funext arg v
  simp only [goStepP, goAtP, AL.ofId?, Model.Semaphore.SL.ofId?, Mutex.ML.ofId?, Bracket.BLam.ofId?,
    behavedU, HS.ofId?, SQ.ofId?, BH.ofId?, isLibId_lib, even_lib, CatsEffectInLean.Model.WF.cloOfId_libFn,
    ite_true, ite_false, Bool.false_eq_true, cloAt, alAt, slAt, mlAt, blamAt, hsAt, sqAt]
  rfl

theorem go_userP (k : Nat) (V : Val) :
    CatsEffectInLean.Std.AtomicCell.dispatch.go behavedU (k + 1) (2 * valToNat V) =
      goUserP Mutex.ML.ofId? Bracket.BLam.ofId? (CatsEffectInLean.Std.AtomicCell.dispatch.go behavedU k) V := by
  rw [go_succP]
  funext arg v
  simp only [goStepP, goUserP, AL.ofId?, Model.Semaphore.SL.ofId?, Mutex.ML.ofId?, Bracket.BLam.ofId?,
    behavedU, HS.ofId?, SQ.ofId?, BH.ofId?, isLibId_user, even_user, CatsEffectInLean.Model.WF.cloOfId_userFn,
    ite_true, ite_false, Bool.false_eq_true, cloAt, bhAt]
  rfl

/-! ## The script codec -/

theorem SOp.ofVal_toVal (op : SOp) : SOp.ofVal op.toVal = some op := by
  cases op; rfl

theorem sopsOf_sopsV (ops : List SOp) : sopsOf (sopsV ops) = ops := by
  simp only [sopsOf, sopsV, lst, unlistV_listV, Option.getD_some]
  induction ops with
  | nil => rfl
  | cons op ops ih => simp [SOp.ofVal_toVal, ih]

end CatsEffectInLean.Proofs.Phase8.ACEnv
