import CatsEffectInLean.Props.Phase7.Semaphore
import CatsEffectInLean.Proofs.Phase8.SingleFiberDefs

/-!
# The environment of the sequential `Semaphore`/`Mutex` harness, for symbolic runs (track P2)

`seqEnv = Mutex.env seqU` (`Props/Phase7/Semaphore.lean`) dispatches a closure id with
`Mutex.dispatch.go seqU 8`: one level of decoding per fuel unit (`Semaphore`, `Mutex`, `Bracket`
closures, then the harness closures `SQ`). The symbolic runs (`Proofs/Phase8/SymRun.lean`) keep
this family abstract (`G`) and rewrite each call with two lemmas:

* `go_succ`: `go (k+1) id = goStep (go k) id` (one level, for an id that is a number);
* `goStep_lib`: `goStep uc (2 * valToNat V + 1) = goAt uc V` (an id with a captured value `V`
  that holds a free variable: the id is decoded by the codec roundtrip, `cloOfId_libFn`).
-/

namespace CatsEffectInLean.Proofs.Phase8.SeqEnv

open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Semaphore

/-- The type of `Mutex.dispatch.go seqU`. -/
abbrev GoT := Nat → Nat → Val → View → UserResult

/-- The environment over a dispatch family `G` (as `Mutex.env`). -/
def envOfG (G : GoT) : UserEnv where
  call id arg refs := G 8 id arg { refs }
  callV := G 8

theorem seqEnv_eq : seqEnv = envOfG (Mutex.dispatch.go seqU) := rfl

/-- One level of `Mutex.dispatch.go u`, with `uc` for the inner calls. -/
def goStep (u : UserEnv) (uc : Nat → Val → View → UserResult) (id : Nat) (arg : Val) (v : View) :
    UserResult :=
  match Model.Semaphore.SL.ofId? id with
  | some l => Model.Semaphore.call uc l arg v
  | none =>
    match Mutex.ML.ofId? id with
    | some l => Mutex.call l arg v
    | none =>
      match Bracket.BLam.ofId? id with
      | some l => Bracket.call uc (fun _ => .error { code := Model.Semaphore.illCode, kind := .fatal }) l arg v
      | none => u.callV id arg v

theorem go_succ (u : UserEnv) (k : Nat) (id : Nat) :
    Mutex.dispatch.go u (k + 1) id = goStep u (Mutex.dispatch.go u k) id := by
  funext arg v
  rfl

/-- `ofCloVal` of a decoded closure value. -/
def cloAt (V : Val) : Option (Nat × Nat × List Val) := (some V).bind ofCloVal

/-- The harness closure `SQ` with closure value `V`. -/
def sqAt (V : Val) : Option SQ :=
  match cloAt V with
  | some (67, 0, [ops]) => some (.go ops)
  | some (67, 1, [.fn l, .nat t, rest]) => some (.record l t rest)
  | some (67, 2, [.fn l]) => some (.inner l)
  | some (67, 3, []) => some .unitF
  | some (67, 4, [.fn l]) => some (.nest l)
  | _ => none

/-- `goStep seqU uc` at the library closure with closure value `V`, decoded. -/
def goAt (uc : Nat → Val → View → UserResult) (V : Val) (arg : Val) (v : View) : UserResult :=
  match (match cloAt V with
      | some (k, tag, fs) => if k == Model.Semaphore.ns then Model.Semaphore.SL.ofFields tag fs else none
      | none => none) with
  | some l => Model.Semaphore.call uc l arg v
  | none =>
    match (match cloAt V with
        | some (k, tag, fs) => if k == Mutex.ns then Mutex.ML.ofFields tag fs else none
        | none => none) with
    | some l => Mutex.call l arg v
    | none =>
      match (match cloAt V with
          | some (k, tag, fs) => if k == Bracket.ns then Bracket.BLam.ofFields tag fs else none
          | none => none) with
      | some l => Bracket.call uc (fun _ => .error { code := Model.Semaphore.illCode, kind := .fatal }) l arg v
      | none =>
        match sqAt V with
        | some h => h.call arg
        | none => { out := .throw { code := Model.Semaphore.illCode, kind := .fatal } }

theorem isLibId_lib (c : Val) : isLibId (2 * valToNat c + 1) = true := by
  simp [isLibId, Nat.add_mod]

theorem goStep_lib (uc : Nat → Val → View → UserResult) (V : Val) :
    goStep seqU uc (2 * valToNat V + 1) = goAt uc V := by
  funext arg v
  simp only [goStep, goAt, Model.Semaphore.SL.ofId?, Mutex.ML.ofId?, Bracket.BLam.ofId?, seqU, SQ.ofId?,
    isLibId_lib, CatsEffectInLean.Model.WF.cloOfId_libFn, ite_true, cloAt, sqAt]
  rfl

/-- The lemma that the symbolic run uses for a library closure. -/
theorem go_lib (k : Nat) (V : Val) :
    Mutex.dispatch.go seqU (k + 1) (2 * valToNat V + 1) = goAt (Mutex.dispatch.go seqU k) V := by
  rw [go_succ, goStep_lib]

/-! ## Copies with the decoder as a parameter

The `Bracket` and `Mutex` closures decode a function field (`BLam.ofId? k` in `callFn`,
`ML.ofId? sId` in `awA`). For a field id `2 * valToNat V + 1` with a free variable in `V`, the
kernel evaluation of that decoder does not stop (it computes `% 2` on a partly unknown number).
These copies take the decoder as an argument, so the symbolic run can keep it abstract and rewrite
each call with `BLam.ofId?_lib` / `ML.ofId?_lib`. They are equal to the originals by `rfl`. -/

namespace BP
open CatsEffectInLean.Model.Bracket

private def ret (v : Val) : UserResult := { out := .ret v }
private def prog (p : IO) : UserResult := { out := .prog p }

def callLeafP (decB : Nat → Option BLam) (uc : Nat → Val → View → UserResult) (ioOf : Val → IO) (k : Nat) (arg : Val) (v : View) :
    UserResult :=
  match decB k with
  -- `(_ => this)(poll)`
  | some (.constThis src) => prog (srcIO ioOf src)
  -- `(_ => fin)(oc)`
  | some (.constFin fin) => prog (srcIO ioOf fin)
  -- `((a, _) => release(a))(a, oc)`
  | some (.dropOc rel) =>
    match arg with
    | .pair a _ => uc rel a v
    | _ => illTyped
  | _ => uc k arg v

/-- Call a function value: also `release(a, _)` of `bracketFull`, whose `release` is a leaf. -/
def callFnP (decB : Nat → Option BLam) (uc : Nat → Val → View → UserResult) (ioOf : Val → IO) (k : Nat) (arg : Val) (v : View) :
    UserResult :=
  match decB k with
  -- `release(a, oc)`
  | some (.relA rel a) => callLeafP decB uc ioOf rel (.pair a arg) v
  | _ => callLeafP decB uc ioOf k arg v

/-- Run closure `l` on `arg` with view `v`. `uc` calls a user function (`env.callV`), `ioOf`
builds an external source. -/
def callP (decB : Nat → Option BLam) (uc : Nat → Val → View → UserResult) (ioOf : Val → IO) (l : BLam) (arg : Val) (v : View) :
    UserResult :=
  match l with
  | .gBody src fin =>
    match arg with
    -- `poll(this).onCancel(finalizer).onError(onError).flatTap(_ => finalizer)` (`IO.scala:500`)
    | .poll m p =>
      prog (.flatMap (.handleErrorWith (.onCancel (IO.applyPoll (srcIO ioOf src) m p) (srcIO ioOf fin))
        (BLam.gOnError fin).fn) (BLam.gTap fin).fn)
    | _ => illTyped
  | .gOnError fin =>
    match arg with
    -- `pf.applyOrElse(t, _ => IO.unit) *> IO.raiseError(t)`; `pf(t) = finalizer.reportError`
    | .err t => prog (.flatMap (reportIO (srcIO ioOf fin)) (BLam.raiseK t).fn)
    | _ => illTyped
  -- `(_ => finalizer)(a).as(a)`
  | .gTap fin => prog (.map (srcIO ioOf fin) (BLam.asK arg).fn)
  | .raiseK e => prog (.error e)
  | .asK a => ret a
  | .reportK =>
    match arg with
    -- `IO.executionContext.flatMap(ec => IO(ec.reportFailure(t)))`
    | .err t => prog (.flatMap .readEC (BLam.reportEc t).fn)
    | _ => illTyped
  | .reportEc e => prog (.delay (BLam.reportThunk e).fn)
  | .reportThunk e => { effects := [.report e], out := .ret .unit }
  | .gcBody src k =>
    match arg with
    -- `val finalized = poll(this).onCancel(finalizer(Outcome.canceled))`;
    -- `finalized.onError(onError).flatTap(...)`
    | .poll m p =>
      andThen (callFnP decB uc ioOf k .ocCanceled v) fun fc =>
        .flatMap (.handleErrorWith (.onCancel (IO.applyPoll (srcIO ioOf src) m p) fc) (BLam.gcOnError k).fn)
          (BLam.gcTap k).fn
    | _ => illTyped
  | .gcOnError k =>
    match arg with
    -- `finalizer(Outcome.errored(e)).reportError *> IO.raiseError(t)`
    | .err t => andThen (callFnP decB uc ioOf k (.ocErrored t) v) fun fe => .flatMap (reportIO fe) (BLam.raiseK t).fn
    | _ => illTyped
  -- `finalizer(Outcome.succeeded(IO.pure(a))).as(a)`
  | .gcTap k => andThen (callFnP decB uc ioOf k (.ocSucceeded arg) v) fun fs => .map fs (BLam.asK arg).fn
  | .bfBody acq use rel =>
    match arg with
    -- `acquire(poll).flatMap { a => ... }`
    | .poll m p => andThen (callFnP decB uc ioOf acq (.poll m p) v) fun ia => .flatMap ia (BLam.bfK use rel m p).fn
    | _ => illTyped
  -- `IO.defer(poll(use(a))).guaranteeCase(release(a, _))`
  | .bfK use rel m p => prog (guaranteeCaseIO (.deferUse use arg m p) (BLam.relA rel arg).id)
  | .deferThunk => ret .unit
  -- `poll(use(a))` (module doc: the thunk's work, in the same `try`)
  | .deferEv use a m p => andThen (callFnP decB uc ioOf use a v) fun u => IO.applyPoll u m p
  -- `release(a, oc)`
  | .relA rel a => callLeafP decB uc ioOf rel (.pair a arg) v
  | .constThis src => prog (srcIO ioOf src)
  | .dropOc rel =>
    match arg with
    -- `(a, _) => release(a)`
    | .pair a _ => uc rel a v
    | _ => illTyped
  | .constFin fin => prog (srcIO ioOf fin)
  | .dgcBody src k =>
    match arg with
    -- `onCancel(poll(fa), fin(Outcome.canceled))`, `onError(finalized)(...)`, `flatTap(handled)(...)`
    | .poll m p =>
      andThen (callFnP decB uc ioOf k .ocCanceled v) fun fc =>
        .flatMap (.handleErrorWith (.onCancel (IO.applyPoll (srcIO ioOf src) m p) fc) (BLam.dgcOnError k).fn)
          (BLam.dgcTap k).fn
    | _ => illTyped
  | .dgcOnError k =>
    match arg with
    -- `pf(e) *> IO.raiseError(t)`, `pf(e) = handleError(fin(Outcome.errored(e)))(_ => ())`
    | .err t =>
      andThen (callFnP decB uc ioOf k (.ocErrored t) v) fun fe => .flatMap (.handleErrorWith fe BLam.unitH.fn) (BLam.raiseK t).fn
    | _ => illTyped
  | .unitH => prog (.pure .unit)
  -- `as(fin(Outcome.succeeded(pure(a))), a)`
  | .dgcTap k => andThen (callFnP decB uc ioOf k (.ocSucceeded arg) v) fun fs => .map fs (BLam.asK arg).fn
  | .dbfBody acq use rel =>
    match arg with
    | .poll m p => andThen (callFnP decB uc ioOf acq (.poll m p) v) fun ia => .flatMap ia (BLam.dbfK use rel m p).fn
    | _ => illTyped
  -- `guaranteeCase(poll(unit >> use(a)))(release(a, _))`
  | .dbfK use rel m p => prog (guaranteeCaseIO (.pollUnitThen use arg m p) (BLam.relA rel arg).id)
  | .thenUse use a => callFnP decB uc ioOf use a v
  | .fbfBody acq use rel =>
    match arg with
    | .poll m p => andThen (callFnP decB uc ioOf acq (.poll m p) v) fun ia => .flatMap ia (BLam.fbfK use rel m p).fn
    | _ => illTyped
  | .fbfK use rel m p => prog (guaranteeCaseIO (.pollDefer use arg m p) (BLam.relA rel arg).id)

theorem callP_eq : callP BLam.ofId? = Bracket.call := by
  funext uc ioOf l arg v
  cases l <;> rfl

end BP

namespace MP
open CatsEffectInLean.Model.Mutex

private def ret (v : Val) : UserResult := { out := .ret v }
private def prog (p : IO) : UserResult := { out := .prog p }

def callP (decM : Nat → Option ML) (l : ML) (arg : Val) (v : View) : UserResult :=
  match l with
  | .obj _ => illTyped
  | .newRef x => { effects := [.allocRef x], out := .ret (.ref v.refs.length) }
  | .mkMutex =>
    match arg with
    | .ref q => ret (mutexV q)
    | _ => illTyped
  | .acq m =>
    match arg with
    -- `acquire(poll)` = `WaitingCell[F].flatMap {...}`; then `.map(a => (a, _ => release(a)))`
    | .poll mm pp => prog (.map (.flatMap (.delay ML.newDeferred.fn) (ML.acqCell m mm pp).fn) (ML.pairRel m).fn)
    | _ => illTyped
  | .newDeferred => { effects := [.allocDeferred], out := .ret (.deferred v.deferreds.length) }
  | .acqCell m mm pp =>
    match arg with
    | .deferred c => prog (.flatMap (.delay (ML.getAndSet m c).fn) (ML.loopK m c mm pp).fn)
    | _ => illTyped
  | .getAndSet m c =>
    match mutexRef? m with
    | some q =>
      match v.refs[q]? with
      | some old => { effects := [.writeRef q (.deferred c)], out := .ret old }
      | none => illTyped
    | none => illTyped
  | .loopK m c mm pp => prog (loopIO m c mm pp v arg)
  | .access m =>
    match mutexRef? m with
    | some q =>
      match v.refs[q]? with
      | some snap => ret (.pair snap (.fn (ML.setter m snap).id))
      | none => illTyped
    | none => illTyped
  | .setter _ _ => illTyped
  | .cas m snap a =>
    match mutexRef? m with
    | some q =>
      match v.refs[q]? with
      | some cur =>
        if cur == snap then { effects := [.writeRef q a], out := .ret (.bool true) }
        else ret (.bool false)
      | none => illTyped
    | none => illTyped
  | .awA c next =>
    match arg with
    | .pair last (.fn sId) =>
      if last == .deferred c then
        -- `setter(nextCell)`: apply the setter value (a Scala function call that builds the `IO`)
        match decM sId with
        | some (.setter m snap) => prog (.delay (ML.cas m snap next).fn)
        | _ => illTyped
      else prog (.pure (.bool false))
    | _ => illTyped
  | .awB c next =>
    match arg with
    | .bool false => prog (.map (Semaphore.completeIO c next) ML.voidK.fn)
    | .bool true => prog (.pure .unit)
    | _ => illTyped
  | .voidK => ret .unit
  | .pairRel m =>
    match arg with
    | .deferred c => ret (.pair arg (.fn (ML.relEc m c).id))
    | _ => illTyped
  | .relEc m c => prog (awakeCellIO m c emptyCell)
  | .opNew => prog newIO
  | .opLockUse m f => prog (lockUseIO m f)

theorem callP_eq : callP ML.ofId? = Mutex.call := by
  funext l arg v
  cases l <;> rfl

end MP

/-- `goStep` with the decoders of the inner calls as arguments. -/
def goStepP (u : UserEnv) (decM : Nat → Option Mutex.ML) (decB : Nat → Option Bracket.BLam)
    (uc : Nat → Val → View → UserResult) (id : Nat) (arg : Val) (v : View) : UserResult :=
  match Model.Semaphore.SL.ofId? id with
  | some l => Model.Semaphore.call uc l arg v
  | none =>
    match Mutex.ML.ofId? id with
    | some l => MP.callP decM l arg v
    | none =>
      match Bracket.BLam.ofId? id with
      | some l => BP.callP decB uc (fun _ => .error { code := Model.Semaphore.illCode, kind := .fatal }) l arg v
      | none => u.callV id arg v

/-- `goAt` with the decoders of the inner calls as arguments. -/
def goAtP (decM : Nat → Option Mutex.ML) (decB : Nat → Option Bracket.BLam)
    (uc : Nat → Val → View → UserResult) (V : Val) (arg : Val) (v : View) : UserResult :=
  match (match cloAt V with
      | some (k, tag, fs) => if k == Model.Semaphore.ns then Model.Semaphore.SL.ofFields tag fs else none
      | none => none) with
  | some l => Model.Semaphore.call uc l arg v
  | none =>
    match (match cloAt V with
        | some (k, tag, fs) => if k == Mutex.ns then Mutex.ML.ofFields tag fs else none
        | none => none) with
    | some l => MP.callP decM l arg v
    | none =>
      match (match cloAt V with
          | some (k, tag, fs) => if k == Bracket.ns then Bracket.BLam.ofFields tag fs else none
          | none => none) with
      | some l => BP.callP decB uc (fun _ => .error { code := Model.Semaphore.illCode, kind := .fatal }) l arg v
      | none =>
        match sqAt V with
        | some h => h.call arg
        | none => { out := .throw { code := Model.Semaphore.illCode, kind := .fatal } }

theorem go_succP (k : Nat) (id : Nat) :
    Mutex.dispatch.go seqU (k + 1) id =
      goStepP seqU Mutex.ML.ofId? Bracket.BLam.ofId? (Mutex.dispatch.go seqU k) id := by
  rw [go_succ]
  funext arg v
  simp only [goStepP, MP.callP_eq, BP.callP_eq]
  rfl

theorem go_libP (k : Nat) (V : Val) :
    Mutex.dispatch.go seqU (k + 1) (2 * valToNat V + 1) =
      goAtP Mutex.ML.ofId? Bracket.BLam.ofId? (Mutex.dispatch.go seqU k) V := by
  rw [go_lib]
  funext arg v
  simp only [goAtP, MP.callP_eq, BP.callP_eq]
  rfl

/-- The `Bracket` closure with closure value `V`. -/
def blamAt (V : Val) : Option Bracket.BLam :=
  match cloAt V with
  | some (k, tag, fs) => if k == Bracket.ns then Bracket.BLam.ofFields tag fs else none
  | none => none

/-- The `Mutex` closure with closure value `V`. -/
def mlAt (V : Val) : Option Mutex.ML :=
  match cloAt V with
  | some (k, tag, fs) => if k == Mutex.ns then Mutex.ML.ofFields tag fs else none
  | none => none

theorem blam_lib (V : Val) : Bracket.BLam.ofId? (2 * valToNat V + 1) = blamAt V := by
  simp only [Bracket.BLam.ofId?, isLibId_lib, CatsEffectInLean.Model.WF.cloOfId_libFn, ite_true, blamAt, cloAt]
  rfl

theorem ml_lib (V : Val) : Mutex.ML.ofId? (2 * valToNat V + 1) = mlAt V := by
  simp only [Mutex.ML.ofId?, isLibId_lib, CatsEffectInLean.Model.WF.cloOfId_libFn, ite_true, mlAt, cloAt]
  rfl

theorem isLibId_user (n : Nat) : isLibId (2 * n) = false := by
  simp [isLibId]

theorem blam_user (n : Nat) : Bracket.BLam.ofId? (2 * n) = none := by
  simp [Bracket.BLam.ofId?, isLibId_user]

theorem ml_user (n : Nat) : Mutex.ML.ofId? (2 * n) = none := by
  simp [Mutex.ML.ofId?, isLibId_user]

/-! ## The script codec -/

theorem SOp.ofVal_toVal (op : SOp) : SOp.ofVal op.toVal = some op := by
  cases op <;> rfl

theorem sopsOf_sopsV (ops : List SOp) : sopsOf (sopsV ops) = ops := by
  simp only [sopsOf, sopsV, unlistV_listV, Option.getD_some]
  induction ops with
  | nil => rfl
  | cons op ops ih => simp [SOp.ofVal_toVal, ih]

end CatsEffectInLean.Proofs.Phase8.SeqEnv
