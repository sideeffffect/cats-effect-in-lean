import Lean
import CatsEffectInLean.Proofs.Phase8.SeqEnv
import CatsEffectInLean.Proofs.Phase8.FuelFix

/-!
# Symbolic runs of one fiber (Phase 8 batch 8.3, track P2)

The tactic `sym_run n` proves a goal
`RunF cfg mm (envOfG (Mutex.dispatch.go seqU)) S T` (`Proofs/Phase8/SingleFiberDefs.lean`) for
families `S`, `T` that hold free variables (the rest of a script, the `Deferred` table, the
output list, the resume tag, the fiber-table entry, the counters). It is the method of track P
(`Proofs/Phase8/SyncHandoffTactic.lean`) without a printed trajectory: the tactic computes each
next state itself.

One step. With the free variables as local hypotheses, the tactic evaluates
`dispatch cfg mm env ⟨S rt g, c, a, false⟩ nc na` with the kernel (`Kernel.whnf`) and builds a
normal form (`symNorm`): constructors all the way down, a closure id with a free variable in its
captured value as `2 * valToNat V + 1`, and stuck terms (for example `seqStepIO m rest`,
`List.length (List.map _ ds)`) as they are. The normal form `.continue ⟨X', C', k, na, false⟩`
gives the next family `fun rt g => (X', C')`.

Where the kernel evaluation stops, the tactic rewrites (`unblock`):

* a call `G k id` of the abstract dispatch family `G` (the harness environment is
  `envOfG G`): by `hG : G (k+1) id = goStep seqU (G k) id`, or, for an id
  `2 * valToNat V + 1`, by `hLib : G (k+1) (2 * valToNat V + 1) = goAt (G k) V`;
* a stuck test, by `simp` with a small set of lemmas (`Nat.beq_refl`, list lookups), when `simp`
  gives a constructor;
* a stuck value (no test), by the same `simp` set when it changes it (`sopsOf_sopsV`).

The proof is built over `G`, `hG`, `hLib` and applied to `Mutex.dispatch.go seqU`, `go_succ`,
`go_lib` at the end, as in track P (the kernel does not unfold the decoding of a symbolic id).
The kernel checks everything at `theorem`; the tactic only finds the term. No axiom, no
`native_decide`.

Track P3 (batch 8.4) generalizes the tactic:

* `Profile`: the names of the dispatch family, its step function and its lemmas, so that one
  tactic serves several harness environments (`sym_run`: `Mutex.dispatch.go seqU`;
  `sym_run_ac`, `SymRunAC.lean`: `AtomicCell.dispatch.go behavedU`). An optional user-id rule
  (`goUserP`, `hUser`) rewrites a call of a user id `2 * valToNat V`.
* A free id in a call `G k id` is rewritten by an equation hypothesis of the goal (for example
  `hf : BH.ofId? f = some h`), as a `Decidable` instance is decided by a hypothesis.
* A state at `IO.cede` gives a `CStep` (`RunF.cede`): the step is `succeededK` of the resumed
  fiber. `stopCede`: with a metavariable target, the run also stops at the first state at
  `.flatMap .cede k` (the cede loop of a behaviour, `ACSeqDefs.CF`).
-/

namespace CatsEffectInLean.Proofs.Phase8.SymRun

open Lean Elab Tactic Meta
open CatsEffectInLean.Model CatsEffectInLean.Model.Codec
open CatsEffectInLean.Proofs.Phase8.SingleFiber CatsEffectInLean.Proofs.Phase8.SeqEnv

/-- Kernel weak head normal form. -/
def kwhnf (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok r => pure r
  | .error ex => throwError "kwhnf: kernel exception {ex.toMessageData {}}"

def kdefeq (a b : Expr) : MetaM Bool := do
  match Kernel.isDefEq (← getEnv) (← getLCtx) a b with
  | .ok r => pure r
  | .error _ => pure false

/-- `2 * valToNat c + 1` → `c`. -/
def matchLibId? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 5).nat? == some 1 then
    let m := e.getArg! 4
    if m.isAppOfArity ``HMul.hMul 6 && (m.getArg! 4).nat? == some 2 then
      let v := m.getArg! 5
      if v.isAppOfArity ``valToNat 1 then some (v.getArg! 0) else none
    else none
  else none

/-- `2 * valToNat c` → `c`. -/
def matchUserId? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 4).nat? == some 2 then
    let v := e.getArg! 5
    if v.isAppOfArity ``valToNat 1 then some (v.getArg! 0) else none
  else none

/-- Delta-unfold the head of `e` until it has the form `2 * valToNat c (+ 1)`, at most `n` steps.
A loop, not a recursive `def` (heavy module: no `partial` constant, `FuelFix.lean`). -/
def unfoldToId (e0 : Expr) (n : Nat := 30) : MetaM (Option Expr) := do
  let mut e := e0
  for i in [0:n+1] do
    if (matchLibId? e).isSome || (matchUserId? e).isSome then return some e
    if i == n then return none
    let e' ← whnfCore e
    if e' != e then
      e := e'
    else
      match ← unfoldDefinition? e with
      | some e' => e := e'
      | none => return none
  return none

/-- `congrArg f h : f a = f b` for `f : α → β`, built without checks (the kernel checks it). -/
def congrArgND (α β f a b h : Expr) : MetaM Expr := do
  let u ← getLevel α
  let v ← getLevel β
  return mkApp6 (mkConst ``congrArg [u, v]) α β a b f h

def transO (p q : Option Expr) : MetaM (Option Expr) :=
  match p, q with
  | none, q => pure q
  | p, none => pure p
  | some p, some q => some <$> mkEqTrans p q

/-- Replace the subterm `t` of `e` (structural equality) by `r`. -/
def replaceSub (e t r : Expr) : Expr := e.replace fun u => if u == t then some r else none

/-- Rewrite `t` to `r` in `e` (with `h : t = r`): `e = e[r/t]`. -/
def rewriteIn (e t r h : Expr) : MetaM (Expr × Expr) := do
  let α ← inferType t
  let β ← inferType e
  let pf ← withLocalDeclD `z α fun z => do
    congrArgND α β (← mkLambdaFVars #[z] (replaceSub e t z)) t r h
  return (replaceSub e t r, pf)

/-- The dispatcher of a harness environment `envOfG goE` and its rewrite lemmas (track P3: one
tactic for several harnesses). `goStepP` takes `u decM decB (G k) id`, `goAtP` and `goUserP` take
`decM decB (G k) V`. The lemmas: `succ : goE (k+1) id = goStepP u decM₀ decB₀ (goE k) id`,
`lib : goE (k+1) (2 * valToNat V + 1) = goAtP decM₀ decB₀ (goE k) V`, and (if the harness has user
closures with captured values) `user : goE (k+1) (2 * valToNat V) = goUserP decM₀ decB₀ (goE k) V`,
with `decM₀ = Mutex.ML.ofId?`, `decB₀ = Bracket.BLam.ofId?`. -/
structure Profile where
  goE : Expr
  u : Expr
  goStepP : Name
  goAtP : Name
  goUserP : Option Name := none
  succ : Name
  lib : Name
  user : Option Name := none
  /-- more lemmas for the `simp` set (for example the script codec of the harness) -/
  simpExtra : List Name := []

/-- The profile of the `Semaphore`/`Mutex` harness (`seqEnv`, track P2). -/
def mutexProfile : Profile where
  goE := mkApp (mkConst ``Mutex.dispatch.go) (mkConst ``CatsEffectInLean.Props.Phase7.Semaphore.seqU)
  u := mkConst ``CatsEffectInLean.Props.Phase7.Semaphore.seqU
  goStepP := ``goStepP
  goAtP := ``goAtP
  succ := ``go_succP
  lib := ``go_libP

structure Ctx where
  prof : Profile
  /-- `∀ k V, G (k+1) (2 * valToNat V) = goUserP decM decB (G k) V` (if the profile has one) -/
  hUser : Option Expr := none
  G : Expr
  envG : Expr
  hG : Expr
  hLib : Expr
  /-- the abstract decoders `decM`, `decB` and their lemmas (lib id, user id, closed id) -/
  decM : Expr
  decB : Expr
  hMlib : Expr
  hMuser : Expr
  hM0 : Expr
  hBlib : Expr
  hBuser : Expr
  hB0 : Expr
  /-- the kernel whnf of `(envOfG G).callV` (that is `G 8`) -/
  callVG : Expr
  u : Expr
  simpCtx : Simp.Context
  /-- the hypotheses of the goal (type, proof): a stuck `Decidable P` instance becomes `isTrue h`
  (`h : P`) or `isFalse h` (`h : ¬P`) -/
  hyps : Array (Expr × Expr) := #[]

/-- Write `(envOfG G).callV` as its whnf `G 8` (the kernel whnf leaves both forms in a term). -/
def normEnv (c : Ctx) (e : Expr) : Expr :=
  e.replace fun x =>
    match x with
    | .app (.const ``CatsEffectInLean.Model.UserEnv.callV _) s => if s == c.envG then some c.callVG else none
    | .proj ``CatsEffectInLean.Model.UserEnv 1 s => if s == c.envG then some c.callVG else none
    | _ => none

/-- The first call of the dispatch family (closed under binders): `G k id`, or
`(envOfG G).callV id` (= `G 8 id`). Returns the subterm, the fuel and the id. -/
def findGCall? (G envG : Expr) (e : Expr) : Option (Expr × Expr × Expr) :=
  e.find? (fun t =>
    !t.hasLooseBVars &&
    match t with
    | .app (.proj ``CatsEffectInLean.Model.UserEnv 1 s) _ => s == envG
    | .app (.app f s) _ =>
      f == G || (f.isConstOf ``CatsEffectInLean.Model.UserEnv.callV && s == envG)
    | _ => false) |>.map fun t =>
      match t with
      | .app (.app f k) id => if f == G then (t, k, id) else (t, mkNatLit 8, t.appArg!)
      | _ => (t, mkNatLit 8, t.appArg!)

def natLitOf? (e : Expr) : MetaM (Option Nat) := do
  match (← kwhnf e) with
  | .lit (.natVal n) => pure (some n)
  | _ => pure none

/-- Run the `simp` set on `e`; `some (e', h)` if it changes `e`. -/
def simpStep (c : Ctx) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let (r, _) ← Simp.main e c.simpCtx (methods := Simp.mkDefaultMethodsCore #[])
  if r.expr == e then return none
  let pf ← match r.proof? with
    | some p => pure p
    | none => mkEqRefl e
  return some (r.expr, pf)

def isCtorApp (e : Expr) : MetaM Bool := do
  match e with
  | .lit _ => return true
  | _ =>
    let f := e.getAppFn
    if !f.isConst then return false
    match (← getEnv).find? f.constName! with
    | some (ConstantInfo.ctorInfo _) => return true
    | _ => return false

/-- A rewrite found by `unblock`: `h : t = r`, and `eNew`, a term definitionally equal to the
blocked term in which `t` occurs (the blockers on the way replaced by their kernel whnf). -/
structure Rw where
  eNew : Expr
  t : Expr
  r : Expr
  h : Expr

/-- `isTrue h` or `isFalse h` for `Decidable P`, from a hypothesis `h : P` or `h : ¬P` of the goal. -/
def hypInst? (c : Ctx) (P : Expr) : MetaM (Option Expr) := do
  for (hty, h) in c.hyps do
    let neg := hty.isAppOfArity ``Not 1
    let Q := if neg then hty.appArg! else hty
    if ← withNewMCtxDepth (isDefEq Q P) then
      return some (if neg then mkApp2 (mkConst ``Decidable.isFalse) P h else mkApp2 (mkConst ``Decidable.isTrue) P h)
  return none

/-- Find one thing that blocks the kernel evaluation of `e1` (a kernel whnf) and a rewrite for it.
The caller rewrites `t` in `eNew` with one motive (a rewrite inside a blocker can change the type
of the blocker, for example of a `brecOn` tuple, so it is not done blocker by blocker).
Recursive calls through `self` (`FuelFix.lean`). -/
def unblockStep (self : Ctx → Expr → Nat → MetaM (Option Rw)) (c : Ctx) (e1 : Expr) (depth : Nat) :
    MetaM (Option Rw) := do
  if depth > 40 then return none
  -- the evaluation stops at a call of the dispatch family: `G k id arg v`
  if e1.getAppFn == c.G && e1.getAppNumArgs ≥ 2 then
    let k := e1.getArg! 0
    let id := e1.getArg! 1
    let t := mkApp2 c.G k id
    let some kn ← natLitOf? k | throwError "unblock: fuel not a literal: {k}"
    if kn == 0 then throwError "unblock: dispatch fuel 0 reached"
    let k' := mkRawNatLit (kn - 1)
    let Gk' := mkApp c.G k'
    let idU := (← unfoldToId id).getD id
    if let some cv := matchLibId? idU then
      let r := mkApp4 (mkConst c.prof.goAtP) c.decM c.decB Gk' cv
      let h ← mkExpectedTypeHint (mkApp2 c.hLib k' cv) (← mkEq t r)
      return some ⟨e1, t, r, h⟩
    else if let (some cv, some gu, some hU) := (matchUserId? idU, c.prof.goUserP, c.hUser) then
      let r := mkApp4 (mkConst gu) c.decM c.decB Gk' cv
      let h ← mkExpectedTypeHint (mkApp2 hU k' cv) (← mkEq t r)
      return some ⟨e1, t, r, h⟩
    else
      -- a closed id, or a free id that the hypotheses of the goal decode (track P3)
      let r := mkApp5 (mkConst c.prof.goStepP) c.u c.decM c.decB Gk' id
      let h := mkApp2 c.hG k' id
      return some ⟨e1, t, r, h⟩
  -- the evaluation stops at a decoder call `decM id` / `decB id`
  if (e1.getAppFn == c.decM || e1.getAppFn == c.decB) && e1.getAppNumArgs ≥ 1 then
    let isM := e1.getAppFn == c.decM
    let dec := e1.getAppFn
    let id := e1.getArg! 0
    let t := mkApp dec id
    let idU := (← unfoldToId id).getD id
    if let some cv := matchLibId? idU then
      let r := mkApp (mkConst (if isM then ``mlAt else ``blamAt)) cv
      let h ← mkExpectedTypeHint (mkApp (if isM then c.hMlib else c.hBlib) cv) (← mkEq t r)
      return some ⟨e1, t, r, h⟩
    if let some cv := matchUserId? idU then
      let n := mkApp (mkConst ``valToNat) cv
      let r ← mkAppOptM ``Option.none #[mkConst (if isM then ``Mutex.ML else ``Bracket.BLam)]
      let h ← mkExpectedTypeHint (mkApp (if isM then c.hMuser else c.hBuser) n) (← mkEq t r)
      return some ⟨e1, t, r, h⟩
    if id.hasFVar then throwError "unblock: decoder call on a symbolic id not in closure form: {id}"
    let r := mkApp (mkConst (if isM then ``Mutex.ML.ofId? else ``Bracket.BLam.ofId?)) id
    let h := mkApp (if isM then c.hM0 else c.hB0) id
    return some ⟨e1, t, r, h⟩
  let blockers : Array Expr ← match e1 with
    | .proj _ _ s => pure #[s]
    | _ =>
      let f := e1.getAppFn
      match f with
      | .proj _ _ s => pure #[s]
      | .const n _ =>
        match (← getEnv).find? n with
        | some (ConstantInfo.recInfo r) =>
          let i := r.getMajorIdx
          if i < e1.getAppNumArgs then pure #[e1.getArg! i] else pure #[]
        | _ => pure #[]
      | _ => pure #[]
  for b in blockers do
    if b.hasLooseBVars then continue
    -- a hypothesis `h : b = r` of the goal (track P3: a decoder call on a free id, `BH.ofId? f`)
    for (hty, h) in c.hyps do
      if let some (_, l, r) := hty.eq? then
        if l.hasFVar && (l == b || (l.getAppFn.isConst && l.getAppFn == b.getAppFn &&
            (← withNewMCtxDepth (isDefEq l b)))) then
          return some ⟨e1, b, r, ← mkExpectedTypeHint h (← mkEq b r)⟩
    -- `decide (a = b)` or `decide ((a == b) = true)` with `a`, `b` equal up to unfolding
    if b.isAppOfArity ``Decidable.decide 2 then
      let P := b.getArg! 0
      if let some (_, l, r) := P.eq? then
        let hP? : Option Expr ← do
          if ← withNewMCtxDepth (isDefEq l r) then
            pure (some (← mkExpectedTypeHint (← mkEqRefl l) P))
          else if l.isAppOfArity ``BEq.beq 4 && r.isConstOf ``Bool.true then
            let x := l.getArg! 2
            let y := l.getArg! 3
            if ← withNewMCtxDepth (isDefEq x y) then
              pure (some (← mkExpectedTypeHint (← mkAppM ``beq_self_eq_true #[x]) P))
            else pure none
          else pure none
        if let some hP := hP? then
          -- rewrite the instance (its `Reflects` proof depends on the `Bool`)
          let inst := b.getArg! 1
          let it := mkApp2 (mkConst ``Decidable.isTrue) P hP
          let pb ← mkAppM ``Subsingleton.elim #[inst, it]
          return some ⟨e1, inst, it, pb⟩
      -- `decide P` with a hypothesis `h : P` or `h : ¬P`
      if let some it ← hypInst? c P then
        let inst := b.getArg! 1
        let pb ← mkAppM ``Subsingleton.elim #[inst, it]
        return some ⟨e1, inst, it, pb⟩
    -- a stuck `Decidable (a = b)` instance with `a`, `b` equal up to unfolding: `isTrue rfl`
    if !b.hasLooseBVars then
      let bty ← whnfR (← inferType b)
      if bty.isAppOfArity ``Decidable 1 then
        if let some (_, l, r) := (bty.getArg! 0).eq? then
          if ← withNewMCtxDepth (isDefEq l r) then
            let P := bty.getArg! 0
            let hP ← mkExpectedTypeHint (← mkEqRefl l) P
            let it := mkApp2 (mkConst ``Decidable.isTrue) P hP
            let pb ← mkAppM ``Subsingleton.elim #[b, it]
            return some ⟨e1, b, it, pb⟩
        -- a stuck `Decidable P` instance that a hypothesis decides
        if let some it ← hypInst? c (bty.getArg! 0) then
          let pb ← mkAppM ``Subsingleton.elim #[b, it]
          return some ⟨e1, b, it, pb⟩
    let b1 ← kwhnf b
    if ← isCtorApp b1 then continue
    if let some rw ← self c b1 (depth + 1) then
      -- `b = b1` by whnf; rewrite `b` in `e1`
      return some { rw with eNew := replaceSub e1 b rw.eNew }
    -- a test that `simp` decides
    if let some (b', pb) ← simpStep c b then
      if ← isCtorApp (← kwhnf b') then
        return some ⟨e1, b, b', pb⟩
  return none

/-- `unblockStep` with 64 levels: the depth check (`depth > 40`) ends the recursion first. -/
def unblock (c : Ctx) (e1 : Expr) (depth : Nat := 0) : MetaM (Option Rw) :=
  fuelFix 64 (fun _ _ _ => throwError "unblock: recursion depth 64 reached") unblockStep c e1 depth

/-- The chain of blockers of `e1` (for the error message of a stuck step). Recursive calls
through `self`. -/
def explainStep (self : Expr → Nat → MetaM String) (e1 : Expr) (n : Nat) : MetaM String := do
  if n > 30 then return "..."
  let f := e1.getAppFn
  let hd := if f.isConst then toString f.constName! else toString (e1.ctorName)
  let b? : Option Expr ← match e1 with
    | .proj _ _ s => pure (some s)
    | _ =>
      if let .proj _ _ s := f then pure (some s) else
      if f.isConst then
        match (← getEnv).find? f.constName! with
        | some (ConstantInfo.recInfo r) =>
          let i := r.getMajorIdx
          if i < e1.getAppNumArgs then pure (some (e1.getArg! i)) else pure none
        | _ => pure none
      else pure none
  match b? with
  | none => return s!"[{hd}] {(← ppExpr e1).pretty.take 400}"
  | some b =>
    let b1 ← kwhnf b
    return s!"[{hd}] major «{(← ppExpr b).pretty.take 200}» -> " ++ (← self b1 (n+1))

/-- `explainStep` with 40 levels: the check `n > 30` ends the recursion first. -/
def explain (e1 : Expr) (n : Nat := 0) : MetaM String :=
  fuelFix 40 (fun _ _ => throwError "explain: recursion depth 40 reached") explainStep e1 n

abbrev SymM := StateRefT (Std.HashMap Expr (Expr × Option Expr)) (StateRefT Nat MetaM)

def isNatTy (e : Expr) : MetaM Bool := do
  let ty ← whnfR (← inferType e)
  return ty.isConstOf ``Nat

def isDataArg (e : Expr) : MetaM Bool := do
  if e.isLambda || e.isForall || e.isSort then return false
  let ty ← inferType e
  let ty ← whnfR ty
  if ty.isSort then return false
  if ty.isForall then return false
  -- instances and proofs are not data
  if (← isProp ty) then return false
  if (← isClass? ty).isSome then return false
  return true

/-! The normal form (`symNorm`). Before track K a `mutual` block of `partial def`s; now each
function takes `rec`, the recursive `symNorm`, and `symNorm` is one `fuelFix` (`FuelFix.lean`). -/

abbrev NormFn := Ctx → Expr → SymM (Expr × Option Expr)

def ctorNorm (rec : NormFn) (c : Ctx) (e1 : Expr) : SymM (Expr × Option Expr) := do
  match e1 with
  | .lit _ => return (e1, none)
  | _ => pure ()
  let f := e1.getAppFn
  let some (ConstantInfo.ctorInfo ci) := (← getEnv).find? f.constName! | throwError "ctorNorm"
  let args := e1.getAppArgs
  let mut newArgs := args
  let mut acc : Expr := mkAppN f (args.extract 0 ci.numParams)
  let mut accPf : Option Expr := none
  for i in [ci.numParams:args.size] do
    let a := args[i]!
    let (a', pa) ← if ← isDataArg a then rec c a else pure (a, none)
    newArgs := newArgs.set! i a'
    accPf ← match accPf, pa with
      | none, none => pure none
      | some p, none => some <$> mkCongrFun p a
      | none, some q => some <$> mkCongrArg acc q
      | some p, some q => some <$> mkCongr p q
    acc := mkApp acc a
  return (mkAppN f newArgs, accPf)

def stuckNorm' (rec : NormFn) (c : Ctx) (e : Expr) : SymM (Expr × Option Expr) := do
  let e0 ← whnfCore e
  if e0 != e then
    let (e1, p1) ← rec c e0
    return (e1, p1)
  if let some (e', p) ← simpStep c e0 then
    let (e'', p2) ← rec c e'
    return (e'', ← transO (some p) p2)
  let f := e0.getAppFn
  if !(f.isConst || f.isFVar) then return (e0, none)
  let args := e0.getAppArgs
  let mut newArgs := args
  let mut acc : Expr := f
  let mut accPf : Option Expr := none
  for i in [0:args.size] do
    let a := args[i]!
    let (a', pa) ← if ← isDataArg a then rec c a else pure (a, none)
    newArgs := newArgs.set! i a'
    accPf ← match accPf, pa with
      | none, none => pure none
      | some p, none => some <$> mkCongrFun p a
      | none, some q => some <$> mkCongrArg acc q
      | some p, some q => some <$> mkCongr p q
    acc := mkApp acc a
  let e1 := mkAppN f newArgs
  if e1 == e0 then return (e0, none)
  -- the arguments changed: maybe it reduces now
  let e2 ← whnfCore e1
  if e2 != e1 then
    let (e3, p3) ← rec c e2
    return (e3, ← transO accPf p3)
  let e1w ← kwhnf e1
  if ← isCtorApp e1w then
    let (e3, p3) ← rec c e1
    return (e3, ← transO accPf p3)
  if let some (e', p) ← simpStep c e1 then
    let (e'', p2) ← rec c e'
    return (e'', ← transO accPf (← transO (some p) p2))
  return (e1, accPf)

/-- A term that the kernel cannot evaluate further: keep its head, normalize the arguments,
apply the `simp` set. -/
def stuckNorm (rec : NormFn) (c : Ctx) (e : Expr) : SymM (Expr × Option Expr) := do
  if (← getThe Nat) > 60 then throwError "stuckNorm loop at {(← ppExpr e).pretty.take 300} // {e.dbgToString.take 600}"
  modifyThe Nat (· + 1)
  let r ← stuckNorm' rec c e
  modifyThe Nat (· - 1)
  return r

def natNorm' (rec : NormFn) (c : Ctx) (e : Expr) : SymM (Expr × Option Expr) := do
  if !e.hasFVar then
    if e.nat?.isSome then return (e, none)
    match (← kwhnf e) with
    | .lit (.natVal n) => return (mkNatLit n, none)
    | e' =>
      -- `Nat.zero`, `Nat.succ …` (a pattern match on a numeral can give these)
      -- a loop, not a `let rec` (heavy module: no `partial` constant): at most 65 `Nat.succ`
      let lit? (x0 : Expr) : MetaM (Option Nat) := do
        let mut x := x0
        let mut k := 0
        for _ in [0:65] do
          let x' ← kwhnf x
          match x' with
          | .lit (.natVal n) => return some (n + k)
          | _ =>
            if x'.isConstOf ``Nat.zero then return some k
            if x'.isAppOfArity ``Nat.succ 1 then
              x := x'.appArg!
              k := k + 1
            else return none
        return none
      match ← lit? e' with
      | some n => return (mkNatLit n, none)
      | none => throwError "natNorm: closed Nat not a literal: {e'}"
  if let some eu ← unfoldToId e then
    if let some v := matchLibId? eu then
      let (v', pv) ← rec c v
      let r := replaceSub eu v v'
      match pv with
      | none => return (r, none)
      | some pv => return (r, some (← rewriteIn eu v v' pv).2)
    if let some v := matchUserId? eu then
      let (v', pv) ← rec c v
      let r := replaceSub eu v v'
      match pv with
      | none => return (r, none)
      | some pv => return (r, some (← rewriteIn eu v v' pv).2)
  stuckNorm rec c e

def natNorm (rec : NormFn) (c : Ctx) (e : Expr) : SymM (Expr × Option Expr) := do
  let (r, p) ← natNorm' rec c e
  -- a literal, if the whnf gives one: a closed term (kernel whnf; a free variable can sit in a
  -- projection that the kernel removes), or a match on a constructor (Meta whnf, for example
  -- `(SOp.rel (m + 1)).tag`). Not the kernel whnf of arithmetic with a free variable: it counts in
  -- unary (`ds.length + 575633280925833`).
  let arith := [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``Nat.add, ``Nat.sub,
    ``Nat.mul, ``Nat.div, ``Nat.mod, ``Nat.succ, ``Nat.pred]
  let w? : Option Expr ←
    if r.nat?.isSome then pure none
    else if !r.hasFVar then some <$> kwhnf r
    else if arith.any (r.getAppFn.isConstOf ·) then pure none
    -- the codec (`valToNat`, powers): large numbers, not a match on a constructor
    else if (r.find? fun x => x.isConstOf ``valToNat || x.isConstOf ``HPow.hPow || x.isConstOf ``Nat.pow).isSome then
      pure none
    else some <$> whnfD r
  if let some w := w? then
    match w with
    | .lit (.natVal n) =>
      let lit := mkNatLit n
      -- two steps: `e = r` (a proof, or structural: `r` is `e` with closed parts) and `r = lit`
      -- (the kernel computes it). The kernel does not compute Nat arithmetic on a term with a free
      -- variable, so a direct `e ≡ lit` can make it count in unary.
      let h1 ← match p with
        | some p => pure p
        | none => mkExpectedTypeHint (← mkEqRefl e) (← mkEq e r)
      let h2 ← mkExpectedTypeHint (← mkEqRefl r) (← mkEq r lit)
      return (lit, some (mkApp6 (mkConst ``Eq.trans [Level.one]) (mkConst ``Nat) e r lit h1 h2))
    | _ => return (r, p)
  return (r, p)

def symNorm' (rec : NormFn) (c : Ctx) (e : Expr) : SymM (Expr × Option Expr) := do
  if e.isFVar then return (e, none)
  if ← isNatTy e then return ← natNorm rec c e
  let e1 ← kwhnf e
  if ← isCtorApp e1 then return ← ctorNorm rec c e1
  match ← unblock c e1 with
  | some rw =>
    let eN := normEnv c rw.eNew
    let (e2, p) ← rewriteIn eN rw.t rw.r rw.h
    let p ← mkExpectedTypeHint p (← mkEq e e2)
    let (e3, p3) ← rec c e2
    return (e3, ← transO (some p) p3)
  | none => stuckNorm rec c e

/-- Recursion depth bound of `symNorm` (a `partial def` before track K). -/
def symNormFuel : Nat := 10000

/-- The normal form of `e` and a proof of `e = nf` (`none`: definitional), cached per run. -/
def symNorm : NormFn :=
  fuelFix symNormFuel (fun _ _ => throwError "symNorm: recursion depth {symNormFuel} reached")
    fun rec c e => do
      if let some r := (← get)[e]? then return r
      let r ← symNorm' rec c e
      modify fun m => m.insert e r
      return r

/-- The simp set of the symbolic runs. -/
def simpNames : List Name :=
  [``Nat.beq_refl, ``sopsOf_sopsV, ``List.length_append, ``List.length_map, ``List.map_append,
   ``List.getElem?_append_right, ``List.getElem?_append_left, ``List.length_cons, ``List.length_nil,
   ``List.getElem?_cons_zero, ``Nat.sub_self, ``Nat.add_sub_cancel_left, ``List.map_cons, ``List.map_nil,
   ``Nat.lt_add_one, ``List.getElem?_map, ``Option.map_some, ``beq_self_eq_true, ``eq_self_iff_true,
   ``decide_true, ``Nat.le_refl]

def mkSimpCtx (extra : List Name := []) : MetaM Simp.Context := do
  let mut s : SimpTheorems := {}
  for n in simpNames ++ extra do
    s ← s.addConst n
  s ← s.addDeclToUnfold ``View.deferred
  Simp.mkContext (config := { decide := false }) (simpTheorems := #[s])

/-- Split `RunF cfg mm env S T` or `RunF1 cfg mm env S T` into its arguments (and `true` for
`RunF1`). -/
def runFArgs? (ty : Expr) : Option (Array Expr × Bool) :=
  if ty.isAppOfArity ``RunF 6 then some (ty.getAppArgs, false)
  else if ty.isAppOfArity ``RunF1 6 then some (ty.getAppArgs, true)
  else none

/-- `true` if the state `s` (a `Prod.mk`) is at `IO.endFiber`. -/
def atEnd (s : Expr) : Bool :=
  s.isAppOfArity ``Prod.mk 4 && (s.getArg! 3).isConstOf ``CatsEffectInLean.Model.IO.endFiber

/-- The term of a state `(X, C)`, if it is `IO.cede`. -/
def isCedeState (s : Expr) : Bool :=
  s.isAppOfArity ``Prod.mk 4 && (s.getArg! 3).isConstOf ``CatsEffectInLean.Model.IO.cede

/-- `true` if the state `s` is at `.flatMap .cede k` (the loop of a behaviour that cedes). -/
def atCedeLoop (s : Expr) : Bool :=
  s.isAppOfArity ``Prod.mk 4 &&
    ((s.getArg! 3).isAppOfArity ``CatsEffectInLean.Model.IO.flatMap 2 &&
      ((s.getArg! 3).getArg! 0).isConstOf ``CatsEffectInLean.Model.IO.cede)

/-- The symbolic run with the dispatcher profile `prof` (at most `maxSteps` steps). A state at
`IO.cede` gives a `CStep` (`RunF.cede`): the step is `succeededK` of the resumed fiber. -/
def symRunWith (prof : Profile) (maxSteps : Nat) (stopCede : Bool := false) : TacticM Unit := do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let some (args, one) := runFArgs? ty | throwError "sym_run: goal is not RunF or RunF1: {ty}"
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
  -- the hypotheses of the goal that are propositions about data (no `∀`, no instance)
  let hyps ← goal.withContext do
    let mut hs : Array (Expr × Expr) := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if t.isForall && !t.isAppOfArity ``Not 1 then continue
      if !(← isProp t) then continue
      hs := hs.push (t, d.toExpr)
    pure hs
  -- Meta reductions of codec terms meet powers such as `2 ^ 476`; evaluate them (GMP) instead of
  -- the warning "exponent … exceeds the threshold"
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
    -- the user-id lemma (a harness with user closures that capture values); else a dummy `True`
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
    let c : Ctx := { prof := prof, hUser := if prof.goUserP.isSome then some hUser else none, G := G, envG := mkApp (mkConst ``envOfG) G, hG := hG, hLib := hLib, u := u, simpCtx := simpCtx, decM := decM, decB := decB, hMlib := hMlib, hMuser := hMuser, hM0 := hM0, hBlib := hBlib, hBuser := hBuser, hB0 := hB0, callVG := callVG, hyps := hyps }
    let sub (e : Expr) : Expr := e.replace fun x => if x == goE then some G else none
    -- `env` may be a reducible abbreviation of `envOfG (Mutex.dispatch.go seqU)`: unfold it, else
    -- the kernel evaluates the real dispatcher (memory explodes)
    let envG := sub (← whnfR env)
    unless envG.containsFVar G.fvarId! do
      throwError "sym_run: the environment is not envOfG ({goE}): {env}"
    let TG := sub T
    -- the chain of families
    let mut fams : Array Expr := #[sub S0]
    let mut stepPfs : Array Expr := #[]
    let mut paramPfs : Array Expr := #[]
    -- `true` at a `cede` step (`RunF.cede` with a `CStep`)
    let mut cedes : Array Bool := #[]
    -- the normal form of the target, for the stop test
    let tNorm? : Option Expr ← if tMVar then pure none else
      withLocalDeclD `rt (mkConst ``ResumeTag) fun rt =>
        withLocalDeclD `g (mkApp (mkConst ``Fiber) M) fun g => do
          let (b, _) ← ((symNorm c (mkApp2 TG rt g)).run' {}).run' 0
          pure (some (← mkLambdaFVars #[rt, g] b))
    let isDone (i : Nat) (S : Expr) : MetaM Bool := do
      if one && i == 0 then return false
      withLocalDeclD `rt (mkConst ``ResumeTag) fun rt =>
        withLocalDeclD `g (mkApp (mkConst ``Fiber) M) fun g => do
          let a := (mkApp2 S rt g).headBeta
          match tNorm? with
          | some tn => return a == (mkApp2 tn rt g).headBeta
          | none => return atEnd a || (stopCede && atCedeLoop a)
    let mut steps := 0
    let mut reached := false
    for i in [0:maxSteps+1] do
      if ← isDone i fams[i]! then
        steps := i
        reached := true
        break
      if i == maxSteps then break
      let S := fams[i]!
      let isCede ← withLocalDeclD `rt (mkConst ``ResumeTag) fun rt =>
          withLocalDeclD `g (mkApp (mkConst ``Fiber) M) fun g => pure (isCedeState (mkApp2 S rt g).headBeta)
      let (S', stepPf) ← withLocalDeclD `rt (mkConst ``ResumeTag) fun rt =>
          withLocalDeclD `g (mkApp (mkConst ``Fiber) M) fun g => do
        let s := (mkApp2 S rt g).headBeta
        if isCede then
          -- `CStep s s'`: `chkRun s`, `s.2 = .cede`, `succeededK cfg mm env s.1 () 0 = (s'.1, .io s'.2)`
          let sx ← mkAppM ``Prod.fst #[s]
          let lhs ← mkAppM ``succeededK #[cfg, mm, envG, sx, mkConst ``CatsEffectInLean.Model.Val.unit, mkNatLit 0]
          let (nf, p) ← ((symNorm c lhs).run' {}).run' 0
          unless nf.isAppOfArity ``Prod.mk 4 && (nf.getArg! 3).isAppOfArity ``CatsEffectInLean.Model.Flow.io 1 do
            throwError "sym_run: cede step {i} does not continue: {← ppExpr nf}"
          let X' := nf.getArg! 2
          let C' := (nf.getArg! 3).appArg!
          let s' ← mkAppM ``Prod.mk #[X', C']
          let S' ← mkLambdaFVars #[rt, g] s'
          let p ← match p with
            | some p => pure p
            | none => mkEqRefl lhs
          let rhs ← mkAppM ``Prod.mk #[← mkAppM ``Prod.fst #[s'], ← mkAppM ``CatsEffectInLean.Model.Flow.io #[← mkAppM ``Prod.snd #[s']]]
          let p ← mkExpectedTypeHint p (← mkEq lhs rhs)
          let chkTy ← mkEq (← mkAppM ``chkRun #[s]) (mkConst ``Bool.true)
          let chkPf ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) chkTy
          let curTy ← mkEq (← mkAppM ``Prod.snd #[s]) (mkConst ``CatsEffectInLean.Model.IO.cede)
          let curPf ← mkExpectedTypeHint (← mkEqRefl (mkConst ``CatsEffectInLean.Model.IO.cede)) curTy
          let stepTy ← mkAppM ``CStep #[cfg, mm, envG, s, s']
          let stepPf ← mkExpectedTypeHint (← mkAppM ``And.intro #[chkPf, ← mkAppM ``And.intro #[curPf, p]]) stepTy
          return (S', ← mkLambdaFVars #[rt, g] stepPf)
        let sx ← mkAppM ``Prod.fst #[s]
        let sc ← mkAppM ``Prod.snd #[s]
        withLocalDeclD `c (mkConst ``Nat) fun cc => withLocalDeclD `a (mkConst ``Nat) fun aa =>
          withLocalDeclD `nc (mkConst ``Nat) fun nc => withLocalDeclD `na (mkConst ``Nat) fun na => do
          let loop ← mkAppM ``CatsEffectInLean.Model.Loop.mk #[sx, sc, cc, aa, mkConst ``Bool.false]
          let lhs ← mkAppM ``dispatch #[cfg, mm, envG, loop, nc, na]
          let (nf, p) ← ((symNorm c lhs).run' {}).run' 0
          -- `.continue ⟨X', C', k, na, false⟩`
          unless nf.isAppOfArity ``StepResult.continue 2 do
            throwError "sym_run: step {i} does not continue: {← explain (← kwhnf nf)}"
          let l' := nf.appArg!
          unless l'.isAppOfArity ``CatsEffectInLean.Model.Loop.mk 6 do throwError "sym_run: step {i}: loop not a constructor"
          let X' := l'.getArg! 1
          let C' := l'.getArg! 2
          let k := l'.getArg! 3
          if X'.containsFVar cc.fvarId! || X'.containsFVar aa.fvarId! || X'.containsFVar nc.fvarId! ||
             X'.containsFVar na.fvarId! || C'.containsFVar cc.fvarId! || C'.containsFVar nc.fvarId! then
            throwError "sym_run: step {i}: the state depends on the counters"
          let s' ← mkAppM ``Prod.mk #[X', C']
          let S' ← mkLambdaFVars #[rt, g] s'
          -- `dispatch … = .continue ⟨s'.1, s'.2, k, na, false⟩`
          let p ← match p with
            | some p => pure p
            | none => mkEqRefl lhs
          let loop' ← mkAppM ``CatsEffectInLean.Model.Loop.mk #[← mkAppM ``Prod.fst #[s'], ← mkAppM ``Prod.snd #[s'], k, na,
            mkConst ``Bool.false]
          let rhs ← mkAppM ``StepResult.continue #[loop']
          let eqTy ← mkEq lhs rhs
          let p ← mkExpectedTypeHint p eqTy
          let exTy ← withLocalDeclD `k (mkConst ``Nat) fun kk => do
            let loopk ← mkAppM ``CatsEffectInLean.Model.Loop.mk #[← mkAppM ``Prod.fst #[s'], ← mkAppM ``Prod.snd #[s'], kk, na,
              mkConst ``Bool.false]
            mkLambdaFVars #[kk] (← mkEq lhs (← mkAppM ``StepResult.continue #[loopk]))
          let ex := mkApp4 (mkConst ``Exists.intro [Level.one]) (mkConst ``Nat) exTy k p
          let allPf ← mkLambdaFVars #[cc, aa, nc, na] ex
          let chkTy ← mkEq (← mkAppM ``chkRun #[s]) (mkConst ``Bool.true)
          let chkPf ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) chkTy
          let stepTy ← mkAppM ``Step #[cfg, mm, envG, s, s']
          let stepPf ← mkExpectedTypeHint (← mkAppM ``And.intro #[chkPf, allPf]) stepTy
          return (S', ← mkLambdaFVars #[rt, g] stepPf)
      -- `Param S`: by `rfl`
      let paramPf ← withLocalDeclD `rt (mkConst ``ResumeTag) fun rt =>
        withLocalDeclD `g (mkApp (mkConst ``Fiber) M) fun g =>
        withLocalDeclD `rt' (mkConst ``ResumeTag) fun rt' =>
        withLocalDeclD `g' (mkApp (mkConst ``Fiber) M) fun g' => do
          let lhs ← mkAppM ``setRG #[(mkApp2 S rt g).headBeta, rt', g']
          let rhs := (mkApp2 S rt' g').headBeta
          let p ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs)
          mkLambdaFVars #[rt, g, rt', g'] p
      fams := fams.push S'
      stepPfs := stepPfs.push stepPf
      paramPfs := paramPfs.push paramPf
      cedes := cedes.push isCede
    unless reached do
      let Sn := fams[fams.size - 1]!
      let msg ← withLocalDeclD `rt (mkConst ``ResumeTag) fun rt =>
          withLocalDeclD `g (mkApp (mkConst ``Fiber) M) fun g => do
        let a := (mkApp2 Sn rt g).headBeta
        let tgt ← match tNorm? with
          | some tn => pure (← ppExpr (mkApp2 tn rt g).headBeta).pretty
          | none => pure "a state at IO.endFiber"
        return s!"{(← ppExpr a).pretty.take 6000}\n---- target ----\n{tgt.take 6000}"
      throwError "sym_run: after {maxSteps} steps the state is not the target:\n{msg}"
    let Sn := fams[steps]!
    let TG := if tMVar then Sn else TG
    if tMVar then
      if Sn.containsFVar G.fvarId! then throwError "sym_run: the end family mentions the dispatch family"
      T.mvarId!.assign Sn
    -- built without type checks (`mkAppN`): the kernel checks the proof
    let mut acc := mkAppN (mkConst ``RunF.refl) #[M, cfg, mm, envG, TG]
    for j in [0:steps] do
      let i := steps - 1 - j
      acc := mkAppN (mkConst (if cedes[i]! then ``RunF.cede else ``RunF.step)) #[M, cfg, mm, envG, fams[i]!, fams[i+1]!, TG, paramPfs[i]!, stepPfs[i]!, acc]
    if one && cedes.size > 0 && cedes[0]! then throwError "sym_run: a RunF1 segment cannot start with a cede"
    let res ← if one then
        -- `RunF1`: `⟨S₁, Param S₀, Step S₀ S₁, RunF S₁ T⟩`; rebuild the chain from `S₁`
        let mut acc1 := mkAppN (mkConst ``RunF.refl) #[M, cfg, mm, envG, TG]
        for j in [0:steps-1] do
          let i := steps - 1 - j
          acc1 := mkAppN (mkConst (if cedes[i]! then ``RunF.cede else ``RunF.step)) #[M, cfg, mm, envG, fams[i]!, fams[i+1]!, TG, paramPfs[i]!, stepPfs[i]!, acc1]
        let pTy ← mkAppM ``Param #[fams[0]!]
        let sTy ← withLocalDeclD `rt (mkConst ``ResumeTag) fun rt =>
          withLocalDeclD `g (mkApp (mkConst ``Fiber) M) fun g => do
            mkForallFVars #[rt, g] (← mkAppM ``Step #[cfg, mm, envG, (mkApp2 fams[0]! rt g).headBeta,
              (mkApp2 fams[1]! rt g).headBeta])
        let rTy := mkAppN (mkConst ``RunF) #[M, cfg, mm, envG, fams[1]!, TG]
        let body := mkApp4 (mkConst ``And.intro) pTy (mkApp2 (mkConst ``And) sTy rTy) paramPfs[0]!
          (mkApp4 (mkConst ``And.intro) sTy rTy stepPfs[0]! acc1)
        let exTy ← withLocalDeclD `S' (← inferType fams[0]!) fun S' => do
          let b ← mkAppM ``And #[← mkAppM ``Param #[fams[0]!],
            ← mkAppM ``And #[← withLocalDeclD `rt (mkConst ``ResumeTag) fun rt =>
                withLocalDeclD `g (mkApp (mkConst ``Fiber) M) fun g => do
                  mkForallFVars #[rt, g] (← mkAppM ``Step #[cfg, mm, envG, (mkApp2 fams[0]! rt g).headBeta,
                    (mkApp2 S' rt g).headBeta]),
              mkAppN (mkConst ``RunF) #[M, cfg, mm, envG, S', TG]]]
          mkLambdaFVars #[S'] b
        pure (mkApp4 (mkConst ``Exists.intro [Level.one]) (← inferType fams[0]!) exTy fams[1]! body)
      else pure acc
    mkLambdaFVars #[G, decM, decB, hG, hLib, hUser, hMlib, hMuser, hM0, hBlib, hBuser, hB0] res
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

/-- `sym_run n`: prove `RunF cfg mm (envOfG (Mutex.dispatch.go seqU)) S T` (or `RunF1`, at least one
step) by at most `n` symbolic steps. The run stops at the first state equal to `T` (after the
normalization). If `T` is a metavariable, the run stops at the first state at `IO.endFiber`, and
`T` becomes that family. -/
elab "sym_run" n:num : tactic => symRunWith mutexProfile n.getNat

end CatsEffectInLean.Proofs.Phase8.SymRun
