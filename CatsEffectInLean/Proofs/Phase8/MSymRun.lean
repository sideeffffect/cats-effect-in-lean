import Lean
import CatsEffectInLean.Proofs.Phase8.SymRun
import CatsEffectInLean.Proofs.Phase8.MChain
import CatsEffectInLean.Proofs.Phase8.SyncHandoffTactic

/-!
# Symbolic runs of one fiber among several (Phase 8 batch 8.6, track Q)

`msym_run n` proves a goal `MChain cfg mm env s t` (`MChain.lean`) for a running state `s` with
free variables: the frame (the other fiber's table entry, the heap fields that the fiber does
not own, the resume tag) and the data of the run (the rest of a script, a queue object id).
It is the driver of `sym_run` (`SymRun.lean`) with `MStep` (no `chkRun`) in place of `Step` and
with plain states in place of families: a hypothesis of the goal (`h : b = r`) rewrites a stuck
subterm `b`, as in `sym_run`, so frame facts such as "the child has no outcome" are hypotheses
or structure updates of free variables.

The run stops at the target `t`, or, if `t` is a metavariable, at the first state at
`IO.endFiber` or after `n` steps. Each step evaluates
`dispatch cfg mm env ⟨s.1, s.2, c, a, false⟩ nc na` with the kernel for free counters, as
`sym_run` does; the dispatcher family stays abstract and is rewritten with the lemmas of a
`Profile`.

`queueProfile`: the queue harness environment `henv` (`Props/Phase7/Queue.lean`) as
`envOfG qG` with `qG _ = henv.callV`. A library closure id `2 * valToNat V + 1` is rewritten with
`henv_callV_lib` (`SyncHandoffTactic.lean`, track P): `henvAt V` decodes the closure from its
captured value `V`. These are the mirrored dispatcher with the id decoded; no copy of a decoder.
-/

namespace CatsEffectInLean.Proofs.Phase8.MSymRun

open Lean Elab Tactic Meta
open CatsEffectInLean.Model CatsEffectInLean.Model.Codec
open CatsEffectInLean.Proofs.Phase8.SingleFiber CatsEffectInLean.Proofs.Phase8.SeqEnv
open CatsEffectInLean.Proofs.Phase8.SymRun
open CatsEffectInLean.Proofs.Phase8.MChain
open CatsEffectInLean.Proofs.Phase8.MultiFiber (MStep)

/-! ## The queue harness as `envOfG` -/

/-- The dispatcher family of the queue harness: every fuel level is `henv.callV` (the queue
closures never call back into the environment). -/
def qG : GoT := fun _ => CatsEffectInLean.Props.Phase7.Queue.henv.callV

theorem henv_eq : CatsEffectInLean.Props.Phase7.Queue.henv = envOfG qG := rfl

/-- One level for an id without a decoded form (a literal id). -/
def qStepP (_u : UserEnv) (_decM : Nat → Option Mutex.ML) (_decB : Nat → Option Bracket.BLam)
    (_uc : Nat → Val → View → UserResult) (id : Nat) : Val → View → UserResult :=
  CatsEffectInLean.Props.Phase7.Queue.henv.callV id

/-- One level for a library closure with captured value `V`: `henvAt V`. -/
def qAtP (_decM : Nat → Option Mutex.ML) (_decB : Nat → Option Bracket.BLam)
    (_uc : Nat → Val → View → UserResult) (V : Val) : Val → View → UserResult :=
  CatsEffectInLean.Proofs.Phase8.SyncHandoffTactic.henvAt V

theorem qG_succ (k : Nat) (id : Nat) :
    qG (k + 1) id = qStepP CatsEffectInLean.Props.Phase7.Queue.henv Mutex.ML.ofId? Bracket.BLam.ofId? (qG k) id := rfl

theorem qG_lib (k : Nat) (V : Val) :
    qG (k + 1) (2 * valToNat V + 1) = qAtP Mutex.ML.ofId? Bracket.BLam.ofId? (qG k) V :=
  CatsEffectInLean.Proofs.Phase8.SyncHandoffTactic.henv_callV_lib V

/-- The profile of the queue harness. -/
def queueProfile : Profile where
  goE := mkConst ``qG
  u := mkConst ``CatsEffectInLean.Props.Phase7.Queue.henv
  goStepP := ``qStepP
  goAtP := ``qAtP
  succ := ``qG_succ
  lib := ``qG_lib
  simpExtra := [``CatsEffectInLean.Model.Codec.unlistV_listV]

/-- `MChain cfg mm env s t`: its arguments. -/
def mchainArgs? (ty : Expr) : Option (Array Expr) :=
  if ty.isAppOfArity ``MChain 6 then some ty.getAppArgs else none

/-- The symbolic run of one fiber among several, with the dispatcher profile `prof`. -/
def msymRunWith (prof : Profile) (maxSteps : Nat) : TacticM Unit := do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let some args := mchainArgs? ty | throwError "msym_run: goal is not MChain: {ty}"
  let M := args[0]!
  let cfg := args[1]!
  let mm := args[2]!
  let env := args[3]!
  let S0 := args[4]!
  let T := args[5]!
  let tMVar := T.isMVar
  let goE := prof.goE
  let u := prof.u
  let GT := mkConst ``GoT
  let simpCtx ← mkSimpCtx prof.simpExtra
  let hyps ← goal.withContext do
    let mut hs : Array (Expr × Expr) := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if t.isForall && !t.isAppOfArity ``Not 1 then continue
      if !(← isProp t) then continue
      hs := hs.push (t, d.toExpr)
    pure hs
  let pf ← withOptions (fun o => exponentiation.threshold.set o 4096) <|
    goal.withContext <| withLocalDeclD `G GT fun G => do
    let MLt := mkConst ``Mutex.ML
    let BLt := mkConst ``Bracket.BLam
    let natT := mkConst ``Nat
    withLocalDeclD `decM (← mkArrow natT (← mkAppM ``Option #[MLt])) fun decM => do
    withLocalDeclD `decB (← mkArrow natT (← mkAppM ``Option #[BLt])) fun decB => do
    let hGTy ← withLocalDeclD `k natT fun k => withLocalDeclD `id natT fun id => do
      mkForallFVars #[k, id] (← mkEq (mkApp2 G (← mkAdd k (mkNatLit 1)) id)
        (mkApp5 (mkConst prof.goStepP) u decM decB (mkApp G k) id))
    withLocalDeclD `hG hGTy fun hG => do
    let hLibTy ← withLocalDeclD `k natT fun k => withLocalDeclD `V (mkConst ``Val) fun V => do
      let idE ← mkAdd (← mkMul (mkNatLit 2) (mkApp (mkConst ``valToNat) V)) (mkNatLit 1)
      mkForallFVars #[k, V] (← mkEq (mkApp2 G (← mkAdd k (mkNatLit 1)) idE)
        (mkApp4 (mkConst prof.goAtP) decM decB (mkApp G k) V))
    withLocalDeclD `hLib hLibTy fun hLib => do
    let hUserTy ← match prof.goUserP with
      | some gu => withLocalDeclD `k natT fun k => withLocalDeclD `V (mkConst ``Val) fun V => do
          let idE ← mkMul (mkNatLit 2) (mkApp (mkConst ``valToNat) V)
          mkForallFVars #[k, V] (← mkEq (mkApp2 G (← mkAdd k (mkNatLit 1)) idE)
            (mkApp4 (mkConst gu) decM decB (mkApp G k) V))
      | none => pure (mkConst ``True)
    withLocalDeclD `hUser hUserTy fun hUser => do
    let libTy (dec atF : Expr) : MetaM Expr := withLocalDeclD `V (mkConst ``Val) fun V => do
      let idE ← mkAdd (← mkMul (mkNatLit 2) (mkApp (mkConst ``valToNat) V)) (mkNatLit 1)
      mkForallFVars #[V] (← mkEq (mkApp dec idE) (mkApp atF V))
    let userTy (dec ty : Expr) : MetaM Expr := withLocalDeclD `n natT fun n => do
      mkForallFVars #[n] (← mkEq (mkApp dec (← mkMul (mkNatLit 2) n)) (← mkAppOptM ``Option.none #[ty]))
    let zeroTy (dec real : Expr) : MetaM Expr := withLocalDeclD `n natT fun n => do
      mkForallFVars #[n] (← mkEq (mkApp dec n) (mkApp real n))
    withLocalDeclD `hMlib (← libTy decM (mkConst ``mlAt)) fun hMlib => do
    withLocalDeclD `hMuser (← userTy decM MLt) fun hMuser => do
    withLocalDeclD `hM0 (← zeroTy decM (mkConst ``Mutex.ML.ofId?)) fun hM0 => do
    withLocalDeclD `hBlib (← libTy decB (mkConst ``blamAt)) fun hBlib => do
    withLocalDeclD `hBuser (← userTy decB BLt) fun hBuser => do
    withLocalDeclD `hB0 (← zeroTy decB (mkConst ``Bracket.BLam.ofId?)) fun hB0 => do
    let callVG ← kwhnf (mkApp (mkConst ``CatsEffectInLean.Model.UserEnv.callV) (mkApp (mkConst ``envOfG) G))
    let c : Ctx := { prof := prof, hUser := (if prof.goUserP.isSome then some hUser else none), G := G, envG := mkApp (mkConst ``envOfG) G, hG := hG, hLib := hLib, u := u, simpCtx := simpCtx, decM := decM, decB := decB, hMlib := hMlib, hMuser := hMuser, hM0 := hM0, hBlib := hBlib, hBuser := hBuser, hB0 := hB0, callVG := callVG, hyps := hyps }
    let sub (e : Expr) : Expr := e.replace fun x => if x == goE then some G else none
    let envG := sub (← whnfR env)
    unless envG.containsFVar G.fvarId! do
      throwError "msym_run: the environment is not envOfG ({goE}): {env}"
    let TG := sub T
    let mut states : Array Expr := #[sub S0]
    let mut stepPfs : Array Expr := #[]
    let tNorm? : Option Expr ← if tMVar then pure none else
      some <$> (do let (b, _) ← ((symNorm c TG).run' {}).run' 0; pure b)
    let isDone (s : Expr) : MetaM Bool := do
      match tNorm? with
      | some tn => return s == tn
      | none => return atEnd s
    let mut reached := false
    for i in [0:maxSteps+1] do
      let s := states[i]!
      if ← isDone s then
        reached := true
        break
      if i == maxSteps then break
      let sx ← mkAppM ``Prod.fst #[s]
      let sc ← mkAppM ``Prod.snd #[s]
      let (s', stepPf) ← withLocalDeclD `c (mkConst ``Nat) fun cc => withLocalDeclD `a (mkConst ``Nat) fun aa =>
          withLocalDeclD `nc (mkConst ``Nat) fun nc => withLocalDeclD `na (mkConst ``Nat) fun na => do
        let loop ← mkAppM ``CatsEffectInLean.Model.Loop.mk #[sx, sc, cc, aa, mkConst ``Bool.false]
        let lhs ← mkAppM ``dispatch #[cfg, mm, envG, loop, nc, na]
        let (nf, p) ← ((symNorm c lhs).run' {}).run' 0
        unless nf.isAppOfArity ``StepResult.continue 2 do
          throwError "msym_run: step {i} does not continue: {← explain (← kwhnf nf)}"
        let l' := nf.appArg!
        unless l'.isAppOfArity ``CatsEffectInLean.Model.Loop.mk 6 do
          throwError "msym_run: step {i}: loop not a constructor"
        let X' := l'.getArg! 1
        let C' := l'.getArg! 2
        let k := l'.getArg! 3
        if X'.containsFVar cc.fvarId! || X'.containsFVar aa.fvarId! || X'.containsFVar nc.fvarId! ||
           X'.containsFVar na.fvarId! || C'.containsFVar cc.fvarId! || C'.containsFVar nc.fvarId! then
          throwError "msym_run: step {i}: the state depends on the counters"
        let s' ← mkAppM ``Prod.mk #[X', C']
        let p ← match p with
          | some p => pure p
          | none => mkEqRefl lhs
        let loop' ← mkAppM ``CatsEffectInLean.Model.Loop.mk #[← mkAppM ``Prod.fst #[s'], ← mkAppM ``Prod.snd #[s'], k, na,
          mkConst ``Bool.false]
        let rhs ← mkAppM ``StepResult.continue #[loop']
        let p ← mkExpectedTypeHint p (← mkEq lhs rhs)
        let exTy ← withLocalDeclD `k (mkConst ``Nat) fun kk => do
          let loopk ← mkAppM ``CatsEffectInLean.Model.Loop.mk #[← mkAppM ``Prod.fst #[s'], ← mkAppM ``Prod.snd #[s'], kk, na,
            mkConst ``Bool.false]
          mkLambdaFVars #[kk] (← mkEq lhs (← mkAppM ``StepResult.continue #[loopk]))
        let ex := mkApp4 (mkConst ``Exists.intro [Level.one]) (mkConst ``Nat) exTy k p
        let allPf ← mkLambdaFVars #[cc, aa, nc, na] ex
        -- `isEndIO s.2 = false`, `s.1.fib.canceled = false`: by the kernel
        let endTy ← mkEq (← mkAppM ``isEndIO #[sc]) (mkConst ``Bool.false)
        let endPf ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.false)) endTy
        let canTy ← mkEq (← mkAppM ``CatsEffectInLean.Model.Fiber.canceled #[← mkAppM ``CatsEffectInLean.Model.Exec.fib #[sx]])
          (mkConst ``Bool.false)
        let canPf ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.false)) canTy
        let stepTy ← mkAppM ``MStep #[cfg, mm, envG, s, s']
        let stepPf ← mkExpectedTypeHint (← mkAppM ``And.intro #[endPf, ← mkAppM ``And.intro #[canPf, allPf]]) stepTy
        return (s', stepPf)
      states := states.push s'
      stepPfs := stepPfs.push stepPf
    if !reached && !tMVar then
      let sn := states[states.size - 1]!
      let tgt ← match tNorm? with
        | some tn => pure (← ppExpr tn).pretty
        | none => pure "a state at IO.endFiber"
      throwError "msym_run: after {maxSteps} steps the state is not the target:\n{(← ppExpr sn).pretty.take 6000}\n---- target ----\n{tgt.take 6000}"
    let steps := stepPfs.size
    let Sn := states[steps]!
    let TG := if tMVar then Sn else TG
    if tMVar then
      if Sn.containsFVar G.fvarId! then throwError "msym_run: the end state mentions the dispatch family"
      T.mvarId!.assign Sn
    let mut acc := mkAppN (mkConst ``MChain.refl) #[M, cfg, mm, envG, TG]
    for j in [0:steps] do
      let i := steps - 1 - j
      acc := mkAppN (mkConst ``MChain.step) #[M, cfg, mm, envG, states[i]!, states[i+1]!, TG, stepPfs[i]!, acc]
    mkLambdaFVars #[G, decM, decB, hG, hLib, hUser, hMlib, hMuser, hM0, hBlib, hBuser, hB0] acc
  let reflF (real : Expr) : MetaM Expr := withLocalDeclD `n (mkConst ``Nat) fun n => do
    mkLambdaFVars #[n] (← mkEqRefl (mkApp real n))
  let mlR := mkConst ``Mutex.ML.ofId?
  let blR := mkConst ``Bracket.BLam.ofId?
  let userPf := match prof.user with
    | some n => mkConst n
    | none => mkConst ``True.intro
  let pf' := mkAppN pf #[goE, mlR, blR, mkConst prof.succ, mkConst prof.lib, userPf,
    mkConst ``ml_lib, mkConst ``ml_user, ← reflF mlR, mkConst ``blam_lib, mkConst ``blam_user, ← reflF blR]
  let pf' ← mkExpectedTypeHint pf' (← instantiateMVars ty)
  goal.assign pf'
  replaceMainGoal []

/-- `lhs = rhs` (`rhs` may be a metavariable): its two sides. -/
def eqArgs? (ty : Expr) : Option (Expr × Expr × Expr) :=
  if ty.isAppOfArity ``Eq 3 then some (ty.getArg! 0, ty.getArg! 1, ty.getArg! 2) else none

/-- Prove `lhs = rhs` by the symbolic normalizer of `msym_run`, with the dispatcher profile
`prof`. With a metavariable `rhs`: assign the normal form of `lhs`. -/
def msymEqWith (prof : Profile) : TacticM Unit := do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let some (_, L, R) := eqArgs? ty | throwError "msym_eq: goal is not an equation: {ty}"
  let tMVar := R.isMVar
  let goE := prof.goE
  let u := prof.u
  let GT := mkConst ``GoT
  let simpCtx ← mkSimpCtx prof.simpExtra
  let hyps ← goal.withContext do
    let mut hs : Array (Expr × Expr) := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if t.isForall && !t.isAppOfArity ``Not 1 then continue
      if !(← isProp t) then continue
      hs := hs.push (t, d.toExpr)
    pure hs
  let pf ← withOptions (fun o => exponentiation.threshold.set o 4096) <|
    goal.withContext <| withLocalDeclD `G GT fun G => do
    let MLt := mkConst ``Mutex.ML
    let BLt := mkConst ``Bracket.BLam
    let natT := mkConst ``Nat
    withLocalDeclD `decM (← mkArrow natT (← mkAppM ``Option #[MLt])) fun decM => do
    withLocalDeclD `decB (← mkArrow natT (← mkAppM ``Option #[BLt])) fun decB => do
    let hGTy ← withLocalDeclD `k natT fun k => withLocalDeclD `id natT fun id => do
      mkForallFVars #[k, id] (← mkEq (mkApp2 G (← mkAdd k (mkNatLit 1)) id)
        (mkApp5 (mkConst prof.goStepP) u decM decB (mkApp G k) id))
    withLocalDeclD `hG hGTy fun hG => do
    let hLibTy ← withLocalDeclD `k natT fun k => withLocalDeclD `V (mkConst ``Val) fun V => do
      let idE ← mkAdd (← mkMul (mkNatLit 2) (mkApp (mkConst ``valToNat) V)) (mkNatLit 1)
      mkForallFVars #[k, V] (← mkEq (mkApp2 G (← mkAdd k (mkNatLit 1)) idE)
        (mkApp4 (mkConst prof.goAtP) decM decB (mkApp G k) V))
    withLocalDeclD `hLib hLibTy fun hLib => do
    let hUserTy ← match prof.goUserP with
      | some gu => withLocalDeclD `k natT fun k => withLocalDeclD `V (mkConst ``Val) fun V => do
          let idE ← mkMul (mkNatLit 2) (mkApp (mkConst ``valToNat) V)
          mkForallFVars #[k, V] (← mkEq (mkApp2 G (← mkAdd k (mkNatLit 1)) idE)
            (mkApp4 (mkConst gu) decM decB (mkApp G k) V))
      | none => pure (mkConst ``True)
    withLocalDeclD `hUser hUserTy fun hUser => do
    let libTy (dec atF : Expr) : MetaM Expr := withLocalDeclD `V (mkConst ``Val) fun V => do
      let idE ← mkAdd (← mkMul (mkNatLit 2) (mkApp (mkConst ``valToNat) V)) (mkNatLit 1)
      mkForallFVars #[V] (← mkEq (mkApp dec idE) (mkApp atF V))
    let userTy (dec ty : Expr) : MetaM Expr := withLocalDeclD `n natT fun n => do
      mkForallFVars #[n] (← mkEq (mkApp dec (← mkMul (mkNatLit 2) n)) (← mkAppOptM ``Option.none #[ty]))
    let zeroTy (dec real : Expr) : MetaM Expr := withLocalDeclD `n natT fun n => do
      mkForallFVars #[n] (← mkEq (mkApp dec n) (mkApp real n))
    withLocalDeclD `hMlib (← libTy decM (mkConst ``mlAt)) fun hMlib => do
    withLocalDeclD `hMuser (← userTy decM MLt) fun hMuser => do
    withLocalDeclD `hM0 (← zeroTy decM (mkConst ``Mutex.ML.ofId?)) fun hM0 => do
    withLocalDeclD `hBlib (← libTy decB (mkConst ``blamAt)) fun hBlib => do
    withLocalDeclD `hBuser (← userTy decB BLt) fun hBuser => do
    withLocalDeclD `hB0 (← zeroTy decB (mkConst ``Bracket.BLam.ofId?)) fun hB0 => do
    let callVG ← kwhnf (mkApp (mkConst ``CatsEffectInLean.Model.UserEnv.callV) (mkApp (mkConst ``envOfG) G))
    let c : Ctx := { prof := prof, hUser := (if prof.goUserP.isSome then some hUser else none), G := G, envG := mkApp (mkConst ``envOfG) G, hG := hG, hLib := hLib, u := u, simpCtx := simpCtx, decM := decM, decB := decB, hMlib := hMlib, hMuser := hMuser, hM0 := hM0, hBlib := hBlib, hBuser := hBuser, hB0 := hB0, callVG := callVG, hyps := hyps }
    let sub (e : Expr) : Expr := e.replace fun x => if x == goE then some G else none
    let LG := sub L
    let (ln, lp) ← ((symNorm c LG).run' {}).run' 0
    let lp ← match lp with
      | some p => pure p
      | none => mkEqRefl LG
    let eqPf ← if tMVar then
        if ln.containsFVar G.fvarId! then throwError "msym_eq: the normal form mentions the dispatch family"
        R.mvarId!.assign ln
        mkExpectedTypeHint lp (← mkEq LG ln)
      else do
        let RG := sub R
        let (rn, rp) ← ((symNorm c RG).run' {}).run' 0
        unless ln == rn do
          throwError "msym_eq: the normal forms differ:\n{(← ppExpr ln).pretty.take 6000}\n---- right ----\n{(← ppExpr rn).pretty.take 6000}"
        let rp ← match rp with
          | some p => pure p
          | none => mkEqRefl RG
        mkEqTrans lp (← mkEqSymm rp)
    mkLambdaFVars #[G, decM, decB, hG, hLib, hUser, hMlib, hMuser, hM0, hBlib, hBuser, hB0] eqPf
  let reflF (real : Expr) : MetaM Expr := withLocalDeclD `n (mkConst ``Nat) fun n => do
    mkLambdaFVars #[n] (← mkEqRefl (mkApp real n))
  let mlR := mkConst ``Mutex.ML.ofId?
  let blR := mkConst ``Bracket.BLam.ofId?
  let userPf := match prof.user with
    | some n => mkConst n
    | none => mkConst ``True.intro
  let pf' := mkAppN pf #[goE, mlR, blR, mkConst prof.succ, mkConst prof.lib, userPf,
    mkConst ``ml_lib, mkConst ``ml_user, ← reflF mlR, mkConst ``blam_lib, mkConst ``blam_user, ← reflF blR]
  let pf' ← mkExpectedTypeHint pf' (← instantiateMVars ty)
  goal.assign pf'
  replaceMainGoal []

/-- `msym_eq`: prove `lhs = rhs` about the queue harness by symbolic normalization. -/
elab "msym_eq" : tactic => msymEqWith queueProfile

/-- `msym_run n`: prove `MChain cfg mm (envOfG qG) s t` (the queue harness) by at most `n`
symbolic steps. With a metavariable `t`: stop at the first state at `IO.endFiber`, or after `n`
steps. -/
elab "msym_run" n:num : tactic => msymRunWith queueProfile n.getNat

end CatsEffectInLean.Proofs.Phase8.MSymRun
