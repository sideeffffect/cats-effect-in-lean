import Lean
import CatsEffectInLean.Props.Phase7.Queue
import CatsEffectInLean.Model.WellFormed
import CatsEffectInLean.Proofs.Lemmas.CertP
import CatsEffectInLean.Proofs.Phase8.FuelFix

/-!
# Symbolic runs of the queue harness (Phase 8 batch 8.2, track P)

Tools for `Proofs/Phase8/SyncHandoff*.lean`: a proof that one closed queue program behaves the same
for **every** element `x` (a free variable), not for one value.

The problem. A library closure keeps its captured values in its id: `2 * valToNat c + 1`
(`Model/Codec.lean`). If `c` holds the free `x`, the kernel cannot decode the id
(`isLibId`, `cloOfId` need the number), so `rfl` gets stuck at each call of such a closure.

The method (`step_norm`). For one scheduler step `runSchedStateP {} counterMaskModel henv 1 [] s = t`:

1. Replace `henv` by a local `E : UserEnv`. Evaluate with the kernel (`Kernel.whnf`); the
   evaluation stops at each call `E.callV id`.
2. Rewrite that call: a symbolic id `2 * valToNat c + 1` by `hLib c : E.callV _ = henvAt c`
   (`henvAt c` is `henv.callV` with the id decoded, `henv_callV_lib`); a literal id by
   `hAll id : E.callV id = henv.callV id`. Go on where the result still differs from `t`
   (`Kernel.isDefEq`); compare closure ids by their captured values, never as numbers.
3. The proof is built over `E`, `hAll`, `hLib` and applied to `henv`, `fun _ => rfl` and
   `henv_callV_lib`. The kernel checks all of it at `theorem`; the tactic only finds the term.

No axiom, no `native_decide`: the kernel checks every step (`#print axioms` in the final module).

Two kernel facts that shape the code: (a) the kernel does not use fast `Nat` arithmetic on a term
with a free variable, so `isDefEq` of a computed id and a number literal can unfold the
arithmetic and not end; the trajectory files therefore print **every** closure id as
`2 * valToNat V (+ 1)`; (b) checking a glue step with `henv` (not `E`) makes the kernel unfold
the stuck decoding; so the proof stays over `E` until the end.
-/

namespace CatsEffectInLean.Proofs.Phase8.SyncHandoffTactic

open Lean Elab Tactic Meta
open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Std

/-- Close `a = b` with `Eq.refl a`; only the kernel checks the definitional equality. -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some (_, a, _) := ty.eq? | throwError "kernel_rfl: not an equality"
  g.assign (← mkEqRefl a)
  replaceMainGoal []

def qcAt (c : Val) : Option QueueConcurrent.QC :=
  match (some c).bind ofCloVal with
  | some (k, tag, fs) => if k == QueueConcurrent.ns then QueueConcurrent.QC.ofFields tag fs else none
  | none => none

def qcObjAt (c : Val) : Option QueueConcurrent.Obj :=
  match (some c).bind ofCloVal with
  | some (50, 100, [.nat k, .nat cap, .ref s]) => (QueueConcurrent.Kind.ofCode k).map fun k => .abs k cap s
  | some (50, 101, [.ref s]) => some (.sync s)
  | _ => none

def qaAt (c : Val) : Option QueueAsync.QA :=
  match (some c).bind ofCloVal with
  | some (k, tag, fs) => if k == QueueAsync.ns then QueueAsync.QA.ofFields tag fs else none
  | none => none

def qaObjAt (c : Val) : Option QueueAsync.Obj :=
  match (some c).bind ofCloVal with
  | some (52, 100, [.nat k, .nat cap, .ref b, .ref t, .ref f]) =>
    if t == b + 1 && f == b + 2 then (QueueAsync.BKind.ofCode k).map fun k => .bnd k cap b else none
  | some (52, 101, [.ref b, .ref t]) => if t == b + 1 then some (.unb b) else none
  | _ => none

def qfAt (c : Val) : Option QueueFactory.QF :=
  match (some c).bind ofCloVal with
  | some (k, tag, fs) => if k == QueueFactory.ns then QueueFactory.QF.ofFields tag fs else none
  | none => none

def qhAt (c : Val) : Option QH :=
  match (some c).bind ofCloVal with
  | some (k, tag, fs) => if k == hns then QH.ofFields tag fs else none
  | none => none

/-- `henv.callV` at the library closure `c`, with the id decoded. -/
def henvAt (c : Val) (a : Val) (v : View) : UserResult :=
  (match (match qcAt c with
      | some l => some (QueueConcurrent.call l a v)
      | none =>
        match qcObjAt c with
        | some _ => some { out := .throw QueueConcurrent.objCallErr }
        | none => none) with
   | some r => some r
   | none =>
     match (match qaAt c with
         | some l => some (QueueAsync.call l a v)
         | none =>
           match qaObjAt c with
           | some _ => some { out := .throw QueueAsync.objCallErr }
           | none => none) with
     | some r => some r
     | none => (qfAt c).map fun l => QueueFactory.QF.call l a).getD
  (match qhAt c with
   | some l => l.call a v
   | none => illTyped)

theorem isLibId_lib (c : Val) : isLibId (2 * valToNat c + 1) = true := by
  simp [isLibId, Nat.add_mod]

theorem henv_callV_lib (c : Val) : henv.callV (2 * valToNat c + 1) = henvAt c := by
  funext a v
  simp only [henv, QueueFactory.env, QueueFactory.call?, QueueConcurrent.call?, QueueAsync.call?,
    QueueConcurrent.QC.ofId?, QueueConcurrent.Obj.ofId?, QueueAsync.QA.ofId?, QueueAsync.Obj.ofId?,
    QueueFactory.QF.ofId?, QH.ofId?, isLibId_lib, CatsEffectInLean.Model.WF.cloOfId_libFn, ite_true]
  rfl

/-- `2 * valToNat c + 1` → `c`. -/
def matchLibId? (e : Expr) : Option Expr :=
  if e.isAppOfArity ``HAdd.hAdd 6 && (e.getArg! 5).nat? == some 1 then
    let m := e.getArg! 4
    if m.isAppOfArity ``HMul.hMul 6 && (m.getArg! 4).nat? == some 2 then
      let v := m.getArg! 5
      if v.isAppOfArity ``valToNat 1 then some (v.getArg! 0) else none
    else none
  else none

/-- `2 * valToNat c` (+ 1 or not) → `c`. -/
def matchId? (e : Expr) : Option Expr :=
  match matchLibId? e with
  | some c => some c
  | none =>
    if e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 4).nat? == some 2 then
      let v := e.getArg! 5
      if v.isAppOfArity ``valToNat 1 then some (v.getArg! 0) else none
    else none

/-- Delta-unfold the head of `e` until it has the form `2 * valToNat c (+ 1)`, at most `n` steps.
A loop, not a recursive `def` (heavy module: no `partial` constant, `FuelFix.lean`). -/
def unfoldToId (e0 : Expr) (n : Nat := 20) : MetaM (Option Expr) := do
  let mut e := e0
  for i in [0:n+1] do
    if (matchId? e).isSome then return some e
    if i == n then return none
    let e' ← whnfCore e
    if e' != e then
      e := e'
    else
      match ← unfoldDefinition? e with
      | some e' => e := e'
      | none => return none
  return none

/-- Kernel weak head normal form. -/
def kwhnf (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) (← getLCtx) e with
  | .ok r => pure r
  | .error _ => throwError "kwhnf: kernel exception"

/-- A subterm `E.callV id` (projection or `UserEnv.callV`): `(term, id)`. -/
def findCall? (E : Expr) (e : Expr) : Option (Expr × Expr) :=
  e.find? (fun t =>
    match t with
    | .app (.proj ``UserEnv 1 s) _ => s == E
    | .app (.app (.const ``UserEnv.callV _) s) _ => s == E
    | _ => false) |>.map fun t => (t, t.appArg!)

/-- `congrArg f h : f a = f b` for `f : α → β`, built without checks (the kernel checks it). -/
def congrArgND (α β f a b h : Expr) : MetaM Expr := do
  let u ← getLevel α
  let v ← getLevel β
  return mkApp6 (mkConst ``congrArg [u, v]) α β a b f h

/-- Replace the subterm `t` of `e` (structural equality) by `r`. -/
def replaceSub (e t r : Expr) : Expr := e.replace fun u => if u == t then some r else none

structure NCtx where
  E : Expr
  henvE : Expr
  /-- `hAll : ∀ n, E.callV n = henv.callV n` -/
  hAll : Expr
  /-- `hLib : ∀ c, E.callV (2 * valToNat c + 1) = henvAt c` -/
  hLib : Expr

/-- The proof stays over the abstract `E`. -/
def inst (_ : NCtx) (e : Expr) : Expr := e

/-- The two mutually recursive functions of `step_norm` (one `fuelFix`, `FuelFix.lean`). -/
structure NFns where
  unblock : NCtx → Expr → MetaM (Option (Expr × Option Expr))
  guided : NCtx → Expr → Expr → MetaM (Expr × Option Expr)

/-- Rewrite one `E` call that blocks the kernel evaluation of `e`. Returns `e2` and a proof of
`inst e = inst e2` (`none`: defeq). Recursive calls through `self`. -/
def unblockStep (self : NFns) (c : NCtx) (e : Expr) : MetaM (Option (Expr × Option Expr)) := do
  let e1 ← kwhnf e
  if let some (t, id) := findCall? c.E e1 then
    if let some cv := matchLibId? id then
      let ty ← mkArrow (mkConst ``Val) (← mkArrow (mkConst ``View) (mkConst ``UserResult))
      let β ← inferType (inst c e)
      let pf ← withLocalDeclD `z ty fun z => do
        let body := inst c (replaceSub e1 t z)
        congrArgND ty β (← mkLambdaFVars #[z] body)
          (mkApp2 (mkConst ``UserEnv.callV) c.E id) (mkApp (mkConst ``henvAt) cv)
          (mkApp c.hLib cv)
      let e2 := replaceSub e1 t (mkApp (mkConst ``henvAt) cv)
      return some (e2, some pf)
    else
      let ty ← mkArrow (mkConst ``Val) (← mkArrow (mkConst ``View) (mkConst ``UserResult))
      let β ← inferType e
      let r := mkApp2 (mkConst ``UserEnv.callV) c.henvE id
      let pf ← withLocalDeclD `z ty fun z => do
        congrArgND ty β (← mkLambdaFVars #[z] (replaceSub e1 t z))
          (mkApp2 (mkConst ``UserEnv.callV) c.E id) r (mkApp c.hAll id)
      return some (replaceSub e1 t r, some pf)
  let blockers : Array Expr ← match e1 with
    | .proj _ _ s => pure #[s]
    | _ =>
      let f := e1.getAppFn
      if f.isConst then
        match (← getEnv).find? f.constName! with
        | some (ConstantInfo.recInfo r) =>
          let i := r.getMajorIdx
          if i < e1.getAppNumArgs then pure #[e1.getArg! i] else pure #[]
        | _ => pure #[]
      else pure #[]
  for b in blockers do
    if let some (b', pb) ← self.unblock c b then
      let e2 := replaceSub e1 b b'
      let pf ← match pb with
        | some pb =>
          let ty ← inferType (inst c b)
          let β ← inferType (inst c e)
          some <$> withLocalDeclD `z ty fun z => do
            congrArgND ty β (← mkLambdaFVars #[z] (inst c (replaceSub e1 b z)))
              (inst c b) (inst c b') pb
        | none => pure none
      return some (e2, pf)
  return none

def transO (p q : Option Expr) : MetaM (Option Expr) :=
  match p, q with
  | none, q => pure q
  | p, none => pure p
  | some p, some q => some <$> mkEqTrans p q

def kdefeq (a b : Expr) : MetaM Bool := do
  match Kernel.isDefEq (← getEnv) (← getLCtx) a b with
  | .ok r => pure r
  | .error _ => pure false

/-- Both sides reduce to the same constructor of a small data type: descend instead of a
kernel comparison of the whole terms. -/
def smallData (e r : Expr) : MetaM Bool := do
  let e1 ← kwhnf e
  let r1 ← kwhnf r
  let (.const fe _) := e1.getAppFn | return false
  let (.const fr _) := r1.getAppFn | return false
  if fe != fr then return false
  match (← getEnv).find? fe with
  | some (ConstantInfo.ctorInfo ci) =>
    return [``CatsEffectInLean.Model.IO, ``CatsEffectInLean.Model.Fn, ``CatsEffectInLean.Model.Val,
      ``List, ``Option, ``Prod].contains ci.induct
  | _ => return false

/-- Make `e` kernel-defeq to `r` (closed): descend where they differ, rewrite the blocking
calls. Returns `e'` and a proof of `inst e = inst e'` (`none`: defeq). Recursive calls through
`self`. -/
def guidedStep (self : NFns) (c : NCtx) (e r : Expr) : MetaM (Expr × Option Expr) := do
  -- a closure id with a captured value: compare the captured values, never the numbers
  if let some v := matchId? r then
    if e == r then return (e, none)
    let some eu ← unfoldToId e | throwError "guided: no id form for {(← ppExpr e).pretty.take 500}"
    let some a := matchId? eu | throwError "guided: impossible"
    let (a', pa) ← self.guided c a v
    let eu' := replaceSub eu a a'
    match pa with
    | none => return (eu', none)
    | some pa =>
      let ty := mkConst ``Val
      let pf ← withLocalDeclD `z ty fun z => do
        congrArgND ty (mkConst ``Nat) (← mkLambdaFVars #[z] (replaceSub eu a z)) a a' pa
      return (eu', some pf)
  if e == r then return (e, none)
  -- literals: compare after kernel whnf (a kernel `isDefEq` of a Nat term and a literal can
  -- unfold the arithmetic)
  if r.isRawNatLit || r.nat?.isSome then
    let e1 ← kwhnf e
    let r1 ← kwhnf r
    if e1 == r1 then return (e, none)
  let ok ← if ← smallData e r then pure false else kdefeq e r
  if ok then return (e, none)
  let e1 ← kwhnf e
  let f := e1.getAppFn
  let env ← getEnv
  let ci? : Option ConstantInfo := if f.isConst then env.find? f.constName! else none
  match ci? with
  | some (ConstantInfo.ctorInfo ci) =>
    let r1 ← kwhnf r
    unless r1.getAppFn.isConstOf f.constName! do
      throwError "guided: constructor mismatch {f} vs {r1.getAppFn}"
    let args := e1.getAppArgs
    let rargs := r1.getAppArgs
    let mut newArgs := args
    let mut acc : Expr := mkAppN f (args.extract 0 ci.numParams)
    let mut accPf : Option Expr := none
    for i in [ci.numParams:args.size] do
      let (a', pa) ← self.guided c args[i]! rargs[i]!
      newArgs := newArgs.set! i a'
      accPf ← match accPf, pa with
        | none, none => pure none
        | some p, none => some <$> mkCongrFun p (inst c args[i]!)
        | none, some q => some <$> mkCongrArg (inst c acc) q
        | some p, some q => some <$> mkCongr p q
      acc := mkApp acc args[i]!
    return (mkAppN f newArgs, accPf)
  | _ =>
    match ← self.unblock c e1 with
    | some (e2, p) =>
      let (e3, p3) ← self.guided c e2 r
      return (e3, ← transO p p3)
    | none => throwError "guided: stuck or different at {(← ppExpr e1).pretty.take 1500}\nexpected {(← ppExpr r).pretty.take 1500}"

/-- Recursion depth bound of `unblock` and `guided` (a `partial def` before track K). -/
def nfnsFuel : Nat := 10000

/-- `unblock` and `guided` with `nfnsFuel` levels. -/
def nfns : NFns :=
  fuelFix nfnsFuel
    { unblock := fun _ _ => throwError "step_norm: recursion depth {nfnsFuel} reached"
      guided := fun _ _ _ => throwError "step_norm: recursion depth {nfnsFuel} reached" }
    fun self => { unblock := unblockStep self, guided := guidedStep self }

/-- Prove `lhs = rhs` where `lhs` mentions `henv`: evaluate `lhs` with the kernel, `henv` held
abstract, each call of a library closure rewritten by `henv_callV_lib`; the kernel checks the
rest against `rhs`. -/
elab "step_norm" : tactic => do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := ty.eq? | throwError "step_norm: not an equality"
  let henvE := mkConst ``henv
  let uenv := mkConst ``UserEnv
  let pf ← withLocalDeclD `E uenv fun E => do
    let hAllTy ← withLocalDeclD `n (mkConst ``Nat) fun n => do
      mkForallFVars #[n] (← mkEq (mkApp2 (mkConst ``UserEnv.callV) E n) (mkApp2 (mkConst ``UserEnv.callV) henvE n))
    withLocalDeclD `hAll hAllTy fun hAll => do
    let hLibTy := (← inferType (mkConst ``henv_callV_lib)).replace fun u => if u == henvE then some E else none
    withLocalDeclD `hLib hLibTy fun hLib => do
    let c : NCtx := { E, henvE, hAll, hLib }
    let lhsE := lhs.replace fun u => if u == henvE then some E else none
    let (e', p) ← nfns.guided c lhsE rhs
    let p ← match p with
      | some p => pure p
      | none => mkEqRefl e'
    let p ← mkExpectedTypeHint p (← mkEq lhsE e')
    let lam ← mkLambdaFVars #[E, hAll, hLib] p
    let allPf ← withLocalDeclD `n (mkConst ``Nat) fun n => do
      mkLambdaFVars #[n] (← mkEqRefl (mkApp2 (mkConst ``UserEnv.callV) henvE n))
    let p' := mkApp3 lam henvE allPf (mkConst ``henv_callV_lib)
    let e'' := e'.replaceFVar E henvE
    mkEqTrans p' (← mkEqRefl e'')
  g.assign pf
  replaceMainGoal []


/-! ## Chains of steps with the replay schedule `[]` -/

/-- `s :: l` is a run with schedule `[]`: each state steps to the next, and is not halted. -/
noncomputable def Chain : Sched CounterMask → List (Sched CounterMask) → Prop
  | _, [] => True
  | s, t :: l => s.halt = none ∧ runSchedStateP {} counterMaskModel henv 1 [] s = t ∧ Chain t l

theorem run_succ_nil (s : Sched CounterMask) (h : s.halt = none) (n : Nat) :
    runSchedStateP {} counterMaskModel henv (n + 1) [] s =
      runSchedStateP {} counterMaskModel henv n [] (runSchedStateP {} counterMaskModel henv 1 [] s) := by
  simp [runSchedStateP, h]

/-- With a halted last state, every fuel gives a state of the chain. -/
theorem chain_mem : ∀ (l : List (Sched CounterMask)) (s : Sched CounterMask), Chain s l →
    (∃ h, ((s :: l).getLast (List.cons_ne_nil _ _)).halt = some h) →
    ∀ n, runSchedStateP {} counterMaskModel henv n [] s ∈ s :: l
  | [], s, _, ⟨_, hh⟩, n => by
    simp only [List.getLast_singleton] at hh
    rw [CatsEffectInLean.Proofs.Lemmas.CertP.run_halted {} counterMaskModel henv hh n []]
    exact List.mem_cons_self
  | t :: l, s, ⟨_, _, _⟩, _, 0 => List.mem_cons_self
  | t :: l, s, ⟨hs, hst, hc⟩, ⟨h, hh⟩, n + 1 => by
    rw [run_succ_nil s hs n, hst]
    refine List.mem_cons_of_mem _ (chain_mem l t hc ⟨h, ?_⟩ n)
    rwa [List.getLast_cons (List.cons_ne_nil _ _)] at hh

/-- Only the last state of a chain is halted. -/
theorem chain_halt : ∀ (l : List (Sched CounterMask)) (s : Sched CounterMask), Chain s l →
    ∀ u ∈ s :: l, u.halt ≠ none → u = (s :: l).getLast (List.cons_ne_nil _ _)
  | [], s, _, u, hu, _ => by simpa using hu
  | t :: l, s, ⟨hs, _, hc⟩, u, hu, hne => by
    rcases List.mem_cons.mp hu with rfl | hu'
    · exact absurd hs hne
    · rw [List.getLast_cons (List.cons_ne_nil _ _)]
      exact chain_halt l t hc u hu' hne

theorem halt_of_obs {s : Sched CounterMask} {o : Obs} (h : s.obs = some o) : s.halt ≠ none := by
  intro hn
  simp [Sched.obs, hn] at h

/-- A chain from `s0` whose last state is `sN`, halted: every observation of `s0` with schedule
`[]` is the observation of `sN`. -/
theorem obs_of_chain (s0 sN : Sched CounterMask) (l : List (Sched CounterMask)) (hc : Chain s0 l)
    (hlast : (s0 :: l).getLast (List.cons_ne_nil _ _) = sN) (hN : ∃ h, sN.halt = some h)
    (n : Nat) (o : Obs) (ho : (runSchedStateP {} counterMaskModel henv n [] s0).obs = some o) :
    sN.obs = some o := by
  have hm := chain_mem l s0 hc (by rw [hlast]; exact hN) n
  have he := chain_halt l s0 hc _ hm (halt_of_obs ho)
  rw [he, hlast] at ho
  exact ho

end CatsEffectInLean.Proofs.Phase8.SyncHandoffTactic
