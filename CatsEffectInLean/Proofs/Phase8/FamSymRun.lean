import Lean
import CatsEffectInLean.Proofs.Phase8.QueueChild
import CatsEffectInLean.Proofs.Phase8.FamChain

/-!
# `fsym_run`: symbolic runs that give family chains (Phase 8 batch 8.9, track Q4)

`fsym_run n` proves a goal `FChain cfg mm env Tr P S T` (`FamChain.lean`) where `S`, `T` are
functions of a frame `w : W` (a structure). It makes one free variable per field of `W`, runs the
symbolic run of `msym_run` (`MSymRun.lean`) from `S ⟨fields⟩` (the conjuncts of `P ⟨fields⟩` are
hypotheses that rewrite stuck subterms, as the hypotheses of an `msym_run` goal), and then
abstracts each state of the run over the fields: state `i` becomes the family
`fun w => state_i[fields := w.fields]`. Each family before the last must meet `Tr`; the tactic
proves `Tr F` by definitional unfolding (`And`, `∀`, and `Eq` by `isDefEq`). A family that is
not transparent (for example a state that stores `H.conts.length`) stops the tactic with the
two sides; the chain must then be cut at that step and the rest stated with a free index.

The dispatch-family setup is the one of `MSymRun.msymRunWith` (a copy of its context code; the
loop is the same).
-/

namespace CatsEffectInLean.Proofs.Phase8.FamSymRun

open Lean Elab Tactic Meta
open CatsEffectInLean.Model CatsEffectInLean.Model.Codec
open CatsEffectInLean.Proofs.Phase8.SingleFiber CatsEffectInLean.Proofs.Phase8.SeqEnv
open CatsEffectInLean.Proofs.Phase8.SymRun
open CatsEffectInLean.Proofs.Phase8.MSymRun
open CatsEffectInLean.Proofs.Phase8.FamChain
open CatsEffectInLean.Proofs.Phase8.MultiFiber (MStep)

/-- The conjuncts of `A ∧ B ∧ ...` (`True`: none). -/
def splitAnd (n : Nat) (e : Expr) : List Expr :=
  fuelFix n (fun e => [e]) (fun self e =>
    if e.isAppOfArity ``And 2 then e.getArg! 0 :: self (e.getArg! 1)
    else if e.isConstOf ``True then []
    else [e]) e

/-- Proofs of the conjuncts of `hp : A₁ ∧ ... ∧ Aₙ` (`n` conjuncts). -/
def andProjs (hp : Expr) (n : Nat) : List Expr :=
  (fuelFix n (fun _ _ => []) (fun self hp k =>
    match k with
    | 0 => []
    | 1 => [hp]
    | k + 1 => mkProj ``And 0 hp :: self (mkProj ``And 1 hp) k)) hp n

/-- Prove a proposition made of `And`, `∀` and `Eq` by definitional unfolding. -/
def proveRflF (n : Nat) (ty : Expr) : MetaM Expr :=
  fuelFix n (fun ty => throwError "fsym_run: Tr proof too deep: {ty}") (fun self ty => do
    let ty ← whnf ty
    if ty.isAppOfArity ``And 2 then
      let a ← self (ty.getArg! 0)
      let b ← self (ty.getArg! 1)
      return mkApp4 (mkConst ``And.intro) (ty.getArg! 0) (ty.getArg! 1) a b
    if ty.isForall then
      return ← forallTelescope ty fun xs body => do
        let p ← self body
        mkLambdaFVars xs p
    if let some (_, l, r) := ty.eq? then
      unless ← isDefEq l r do
        throwError "fsym_run: a family is not transparent:\n{(← ppExpr l).pretty.take 4000}\n=?=\n{(← ppExpr r).pretty.take 4000}"
      return ← mkExpectedTypeHint (← mkEqRefl l) ty
    throwError "fsym_run: cannot prove by unfolding: {ty}") ty

/-- Reduce projections of constructor applications (`(CFr.mk a b c d).H` to `d`); other
projections (of free variables) stay as they are. -/
def reduceCtorProjs (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun u => do
    match u with
    | .proj _ _ _ =>
      match ← reduceProj? u with
      | some v => return .done v
      | none => return .done u
    | _ =>
      if let .const n _ := u.getAppFn then
        if let some info ← getProjectionFnInfo? n then
          if u.getAppNumArgs == info.numParams + 1 then
            let a := u.appArg!
            if (← isConstructorApp a) then
              let v ← withReducible (whnf u)
              if v != u then return .visit v
      return .done u)

/-- `FChain cfg mm env Tr P S T`: its arguments. -/
def fchainArgs? (ty : Expr) : Option (Array Expr) :=
  if ty.isAppOfArity ``FChain 9 then some ty.getAppArgs else none

/-- The free variables of the symbolic context (dispatch family, decoders and their lemmas). -/
structure SymVars where
  G : Expr
  envG : Expr
  all : Array Expr

/-- Run `k` in the symbolic context of `prof` (the context code of `MSymRun.msymRunWith`). -/
def withSymCtx {α : Type} (prof : Profile) (env : Expr) (hyps : Array (Expr × Expr))
    (k : Ctx → SymVars → MetaM α) : MetaM α := do
  let u := prof.u
  let GT := mkConst ``GoT
  let simpCtx ← mkSimpCtx prof.simpExtra
  withOptions (fun o => exponentiation.threshold.set o 4096) <|
    withLocalDeclD `G GT fun G => do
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
  let goE := prof.goE
  let envG := (← whnfR env).replace fun x => if x == goE then some G else none
  unless envG.containsFVar G.fvarId! do
    throwError "fsym_run: the environment is not envOfG ({goE}): {env}"
  k c { G := G, envG := envG, all := #[G, decM, decB, hG, hLib, hUser, hMlib, hMuser, hM0, hBlib, hBuser, hB0] }

/-- Apply the symbolic-context lambda `pf` (over `SymVars.all`) to the real dispatch family and
decoders of `prof`. -/
def applySymCtx (prof : Profile) (pf : Expr) : MetaM Expr := do
  let reflF (real : Expr) : MetaM Expr := withLocalDeclD `n (mkConst ``Nat) fun n => do
    mkLambdaFVars #[n] (← mkEqRefl (mkApp real n))
  let mlR := mkConst ``Mutex.ML.ofId?
  let blR := mkConst ``Bracket.BLam.ofId?
  let userPf := match prof.user with
    | some n => mkConst n
    | none => mkConst ``True.intro
  return mkAppN pf #[prof.goE, mlR, blR, mkConst prof.succ, mkConst prof.lib, userPf,
    mkConst ``ml_lib, mkConst ``ml_user, ← reflF mlR, mkConst ``blam_lib, mkConst ``blam_user, ← reflF blR]

/-- One symbolic step of state `s` (`i`: its index, for messages): the next state and the
`MStep` proof. -/
def symStep (c : Ctx) (cfg mm envG s : Expr) (i : Nat) : MetaM (Expr × Expr) := do
  let sx ← mkAppM ``Prod.fst #[s]
  let sc ← mkAppM ``Prod.snd #[s]
  withLocalDeclD `c (mkConst ``Nat) fun cc => withLocalDeclD `a (mkConst ``Nat) fun aa =>
      withLocalDeclD `nc (mkConst ``Nat) fun nc => withLocalDeclD `na (mkConst ``Nat) fun na => do
    let loop ← mkAppM ``CatsEffectInLean.Model.Loop.mk #[sx, sc, cc, aa, mkConst ``Bool.false]
    let lhs ← mkAppM ``dispatch #[cfg, mm, envG, loop, nc, na]
    let (nf, p) ← ((symNorm c lhs).run' {}).run' 0
    unless nf.isAppOfArity ``StepResult.continue 2 do
      throwError "fsym_run: step {i} does not continue: {← explain (← kwhnf nf)}"
    let l' := nf.appArg!
    unless l'.isAppOfArity ``CatsEffectInLean.Model.Loop.mk 6 do
      throwError "fsym_run: step {i}: loop not a constructor"
    let X' := l'.getArg! 1
    let C' := l'.getArg! 2
    let k := l'.getArg! 3
    if X'.containsFVar cc.fvarId! || X'.containsFVar aa.fvarId! || X'.containsFVar nc.fvarId! ||
       X'.containsFVar na.fvarId! || C'.containsFVar cc.fvarId! || C'.containsFVar nc.fvarId! then
      throwError "fsym_run: step {i}: the state depends on the counters"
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
    let endTy ← mkEq (← mkAppM ``isEndIO #[sc]) (mkConst ``Bool.false)
    let endPf ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.false)) endTy
    let canTy ← mkEq (← mkAppM ``CatsEffectInLean.Model.Fiber.canceled #[← mkAppM ``CatsEffectInLean.Model.Exec.fib #[sx]])
      (mkConst ``Bool.false)
    let canPf ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.false)) canTy
    let stepTy ← mkAppM ``MStep #[cfg, mm, envG, s, s']
    let stepPf ← mkExpectedTypeHint (← mkAppM ``And.intro #[endPf, ← mkAppM ``And.intro #[canPf, allPf]]) stepTy
    return (s', stepPf)

/-- Split a hypothesis `h : A ∧ B` (after unfolding definitions) into its conjuncts. -/
def splitHyp (n : Nat) (t h : Expr) : MetaM (Array (Expr × Expr)) :=
  fuelFix n (fun t h => pure #[(t, h)]) (fun self t h => do
    let t' ← whnf t
    if t'.isAppOfArity ``And 2 then
      return (← self (t'.getArg! 0) (mkProj ``And 0 h)) ++ (← self (t'.getArg! 1) (mkProj ``And 1 h))
    return #[(t, h)]) t h

/-- The hypotheses of the local context (type, proof) for the rewriting of stuck subterms; a
conjunction (also behind a definition, such as `QueueDec.DecQ`) gives its conjuncts. -/
def ctxHyps : MetaM (Array (Expr × Expr)) := do
  let mut hyps : Array (Expr × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isForall && !t.isAppOfArity ``Not 1 then continue
    if !(← isProp t) then continue
    hyps := hyps ++ (← splitHyp 8 t d.toExpr)
  return hyps

/-- The fields of a structure type `W` as free variables, and `W.mk fields`. -/
def withFields {α : Type} (W : Expr) (k : Name → Array Expr → Expr → MetaM α) : MetaM α := do
  let Wwh ← whnf W
  let .const sn lvls := Wwh.getAppFn | throwError "fsym_run: the frame type is not a structure: {W}"
  let some _ := getStructureInfo? (← getEnv) sn | throwError "fsym_run: {sn} is not a structure"
  let ctorVal := getStructureCtor (← getEnv) sn
  let ctorTy ← instantiateForall (← instantiateTypeLevelParams ctorVal.toConstantVal lvls) Wwh.getAppArgs
  forallTelescope ctorTy fun fields _ => do
    k sn fields (mkAppN (mkConst ctorVal.name lvls) (Wwh.getAppArgs ++ fields))

/-- The symbolic run of a family chain, with the dispatcher profile `prof`. -/
def fsymRunWith (prof : Profile) (maxSteps : Nat) : TacticM Unit := do
  let goal ← getMainGoal
  let ty ← whnfR (← instantiateMVars (← goal.getType))
  let some args := fchainArgs? ty | throwError "fsym_run: goal is not FChain: {ty}"
  let M := args[0]!
  let cfg := args[1]!
  let mm := args[2]!
  let env := args[3]!
  let W := args[4]!
  let Tr := args[5]!
  let P := args[6]!
  let S := args[7]!
  let T := args[8]!
  let goE := prof.goE
  let pf ← goal.withContext do
    withFields W fun sn fields wCtor => do
    let S0 ← reduceCtorProjs (mkApp S wCtor).headBeta
    let tMVar := (← instantiateMVars T).getAppFn.isMVar
    let T0 ← if tMVar then pure S0 else reduceCtorProjs (mkApp T wCtor).headBeta
    let Pw ← reduceCtorProjs (← whnf (mkApp P wCtor))
    let conjs := splitAnd 64 Pw
    let hypDecls : Array (Name × (Array Expr → MetaM Expr)) :=
      (conjs.toArray.mapIdx fun i t => ((Name.mkSimple s!"hP{i}"), fun _ => pure t))
    withLocalDeclsD hypDecls fun hypFVs => do
    let hyps ← ctxHyps
    withSymCtx prof env hyps fun c sv => do
    let G := sv.G
    let envG := sv.envG
    let sub (e : Expr) : Expr := e.replace fun x => if x == goE then some G else none
    let TG := sub T0
    let mut states : Array Expr := #[sub S0]
    let mut stepPfs : Array Expr := #[]
    let (tn, _) ← if tMVar then pure (TG, none) else ((symNorm c TG).run' {}).run' 0
    let mut reached := false
    for i in [0:maxSteps+1] do
      let s := states[i]!
      if (!tMVar && s == tn) || (tMVar && i > 0 && atEnd s) then
        reached := true
        break
      if i == maxSteps then
        if tMVar then reached := true
        break
      let (s', stepPf) ← symStep c cfg mm envG s i
      states := states.push s'
      stepPfs := stepPfs.push stepPf
    if !reached then
      let sn := states[states.size - 1]!
      throwError "fsym_run: after {maxSteps} steps the state is not the target:\n{(← ppExpr sn).pretty.take 6000}\n---- target ----\n{(← ppExpr tn).pretty.take 6000}"
    let steps := stepPfs.size
    -- the families: abstract each state over the fields
    withLocalDeclD `w W fun w => do
    let projsW := (List.range fields.size).toArray.map fun j => mkProj sn j w
    withLocalDeclD `hP (mkApp P w) fun hP => do
    let projsP := (andProjs hP conjs.length).toArray
    let fam (i : Nat) : MetaM Expr := do
      let st := states[i]!
      for h in hypFVs do
        if st.containsFVar h.fvarId! then throwError "fsym_run: state {i} mentions a hypothesis"
      if st.containsFVar G.fvarId! then throwError "fsym_run: state {i} mentions the dispatch family"
      mkLambdaFVars #[w] (st.replaceFVars fields projsW)
    if tMVar then
      let Ti ← instantiateMVars T
      let args := Ti.getAppArgs
      unless args.all (·.isFVar) do throwError "fsym_run: the target is not a metavariable pattern: {Ti}"
      Ti.getAppFn.mvarId!.assign (← mkLambdaFVars args (← fam steps))
    -- `Tr` of each family before the last, in run order (the first failure is reported)
    let mut trPfs : Array Expr := #[]
    for i in [0:steps] do
      let F ← if i == 0 then pure S else fam i
      let trPf ← try proveRflF 200 (mkApp Tr F) catch e =>
        throwError "fsym_run: family {i} (after {i} steps): {e.toMessageData}"
      trPfs := trPfs.push trPf
    let mut acc := mkAppN (mkConst ``FChain.refl) #[M, cfg, mm, envG, W, Tr, P, T]
    for j in [0:steps] do
      let i := steps - 1 - j
      let F ← if i == 0 then pure S else fam i
      let F' ← if i + 1 == steps then pure T else fam (i + 1)
      let stepFam ← mkLambdaFVars #[w, hP]
        (mkAppN (← mkLambdaFVars (fields ++ hypFVs) stepPfs[i]!) (projsW ++ projsP)).headBeta
      acc := mkAppN (mkConst ``FChain.step) #[M, cfg, mm, envG, W, Tr, P, F, F', T, trPfs[i]!, stepFam, acc]
    mkLambdaFVars sv.all acc
  let pf' ← applySymCtx prof pf
  let pf' ← mkExpectedTypeHint pf' (← instantiateMVars ty)
  goal.assign pf'
  replaceMainGoal []

/-- The `k`-th state of the symbolic run from the family `S` (over the frame `W`), as a family
over `W`. Generalization (for a state right after an allocation of a shared resource, so that
the next chain has the index as a parameter): if `cE` is given, `H.conts ++ [x]` becomes
`H.conts` and `H.conts.length` becomes `cE`; if `hdE` is given, `H.handles + 1` becomes
`H.handles` and `H.handles` becomes `hdE` (`H`: the field of type `Heap`). -/
def fsymStateWith (prof : Profile) (cfg mm env S : Expr) (k : Nat) (cE hdE : Option Expr)
    (P? : Option Expr := none) : TacticM Expr := do
  let Sty ← inferType S
  let .forallE _ W _ _ := Sty | throwError "fsym_state: not a family: {Sty}"
  let goE := prof.goE
  withFields W fun sn fields wCtor => do
    let S0 ← reduceCtorProjs (mkApp S wCtor).headBeta
    let conjs ← match P? with
      | some P => do pure (splitAnd 64 (← reduceCtorProjs (← whnf (mkApp P wCtor))))
      | none => pure []
    let hypDecls : Array (Name × (Array Expr → MetaM Expr)) :=
      (conjs.toArray.mapIdx fun i t => ((Name.mkSimple s!"hP{i}"), fun _ => pure t))
    withLocalDeclsD hypDecls fun hPs => do
    let hyps ← ctxHyps
    withSymCtx prof env hyps fun c sv => do
      let sub (e : Expr) : Expr := e.replace fun x => if x == goE then some sv.G else none
      let mut st := sub S0
      for i in [0:k] do
        if i > 0 && atEnd st then break
        let (s', _) ← symStep c cfg mm sv.envG st i
        st := s'
      let s := st
      if s.containsFVar sv.G.fvarId! then throwError "fsym_state: the state mentions the dispatch family"
      for h in hPs do
        if s.containsFVar h.fvarId! then throwError "fsym_state: the state mentions a precondition fact"
      -- generalize
      let mut Hf? : Option Expr := none
      for f in fields do
        if (← inferType f).isConstOf ``CatsEffectInLean.Model.Heap then Hf? := some f
      let s2 ← match Hf? with
        | none => pure s
        | some H => do
          let conts ← mkAppM ``CatsEffectInLean.Model.Heap.conts #[H]
          let handles ← mkAppM ``CatsEffectInLean.Model.Heap.handles #[H]
          let len ← mkAppM ``List.length #[conts]
          let hd1 ← mkAdd handles (mkNatLit 1)
          let mut out := s
          if let some cv := cE then
            out ← Meta.transform out (pre := fun e => do
              if e.isAppOfArity ``HAppend.hAppend 6 && e.getArg! 4 == conts then return .done conts
              if ← pure (e.isAppOfArity ``List.length 2) <&&> isDefEq e len then return .done cv
              return .continue)
          if let some hv := hdE then
            out ← Meta.transform out (pre := fun e => do
              if ← pure (e.isAppOfArity ``HAdd.hAdd 6) <&&> isDefEq e hd1 then return .done handles
              if e == handles then return .done hv
              return .continue)
          pure out
      let projs := (List.range fields.size).toArray.map fun j => mkProj sn j
      withLocalDeclD `w W fun w => do
        mkLambdaFVars #[w] (s2.replaceFVars fields (projs.map (· w)))

/-- `fsym_state S k`: close a goal `W → LState M` (a definition) with the `k`-th state of the
symbolic run (queue profile with the queue codec) from `S`, or with the first state at
`IO.endFiber` if the run gets there in fewer steps. `fsym_state_c S k c`: generalize
the cont cell index to `c`; `fsym_state_h S k hd`: the handle to `hd`. -/
def queueProfileQ' : Profile :=
  { queueProfile with simpExtra := [``CatsEffectInLean.Model.Codec.unlistV_listV, ``CatsEffectInLean.Proofs.Phase8.QueueChild.unlistV_pair_listV] }

def fsymStateTac (S : Syntax) (k : Nat) (cS hS : Option Syntax) (pS : Option Syntax := none) :
    TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let ty ← instantiateMVars (← goal.getType)
    let S ← Term.elabTerm S (some ty) |>.run'
    let S ← instantiateMVars S
    let cE ← match cS with
      | some s => some <$> (Term.elabTerm s (some (mkConst ``Nat)) |>.run')
      | none => pure none
    let hE ← match hS with
      | some s => some <$> (Term.elabTerm s (some (mkConst ``Nat)) |>.run')
      | none => pure none
    let cfg ← Term.elabTerm (← `(({} : CatsEffectInLean.Model.Config))) none |>.run'
    let mm := mkConst ``CatsEffectInLean.Model.counterMaskModel
    let env := mkApp (mkConst ``envOfG) (mkConst ``qG)
    let P? ← match pS with
      | some p => do
        let Sty ← inferType S
        let .forallE _ W _ _ := Sty | throwError "fsym_state: not a family: {Sty}"
        some <$> (Term.elabTerm p (some (← mkArrow W (mkSort 0))) |>.run')
      | none => pure none
    let e ← fsymStateWith queueProfileQ' cfg mm env S k cE hE P?
    unless ← isDefEq (← inferType e) ty do throwError "fsym_state: type mismatch"
    goal.assign e
    replaceMainGoal []

elab "fsym_state " S:term:max k:num : tactic => fsymStateTac S k.getNat none none
elab "fsym_state_c " S:term:max k:num c:term:max : tactic => fsymStateTac S k.getNat (some c) none
elab "fsym_state_h " S:term:max k:num h:term:max : tactic => fsymStateTac S k.getNat none (some h)
/-- `fsym_state_pre S k P`: as `fsym_state`, with the facts of the precondition `P w` (for
example the cont cell that a step reads). -/
elab "fsym_state_pre " S:term:max k:num P:term:max : tactic =>
  fsymStateTac S k.getNat none none (some P)

/-- `fsym_run n`: prove `FChain cfg mm (envOfG qG) Tr P S T` (the queue harness) by at most `n`
symbolic steps. With a metavariable `T`: stop at the first state at `IO.endFiber`, or after `n`
steps, and assign the family of that state. -/
elab "fsym_run" n:num : tactic => fsymRunWith queueProfile n.getNat

/-- `fsym_run_q n`: `fsym_run` with the queue state codec (`QueueChild.queueProfileQ`). -/
elab "fsym_run_q" n:num : tactic => fsymRunWith queueProfileQ' n.getNat

end CatsEffectInLean.Proofs.Phase8.FamSymRun
