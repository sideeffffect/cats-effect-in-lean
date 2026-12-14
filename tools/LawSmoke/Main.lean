import CatsEffectInLean.Props.IO.MonadCancelLaws
import CatsEffectInLean.Model.EnumP

/-!
# `lawsmoke`: random search of two open `MonadCancel` laws at `IO` (Phase 8, track E)

`laws.MonadCancelLaws.onCancelAssociatesOverUncancelableBoundary.IO` and
`laws.MonadCancelLaws.uncancelablePollIsIdentity.IO` (`Props/IO/MonadCancelLaws.lean`): both
sides are compared by their exact outcome sets over all schedules with preemption
(`checkEqvP` / `checkNotEqvP` of `Model/EnumP.lean`, the decision procedure of `EqvP` up to a
state bound). `fa` and `fin` are random closed program trees; each user function the tree needs
gets its own id in a table (constant code, so the hypotheses `IOI.Lam.constProg` and
`IOI.Lam.pollApply` hold by construction). Both sides must pass `WF.progOK` with no handle.

    lake exe lawsmoke [samples] [base] [depth]

Output per law: `(equal, different, inconclusive (state bound), hypothesis failures)`.
A `different` sample is a counterexample candidate; it is printed.
-/

open CatsEffectInLean.Model

namespace LawSmoke

def next (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648

/-- The user table: index `n` is user id `2 n`. Index 0 is reserved for the law lambdas. -/
structure Gen where
  x : Nat
  tab : Array UserResult

def Gen.rand (g : Gen) (m : Nat) : Nat × Gen := let x := next g.x; ((x / 8) % m, { g with x })

def Gen.add (g : Gen) (r : UserResult) : Nat × Gen := (2 * g.tab.size, { g with tab := g.tab.push r })

/-- A random closed program of depth at most `d`. Leaves: pure, error, canceled, cede, sleep,
emit. Nodes: flatMap with a constant continuation, onCancel, uncancelable with a constant body,
attempt, handleErrorWith, start (handle ignored). -/
def genLeaf (g : Gen) : IO × Gen :=
  let (k, g) := g.rand 7
  if k == 0 then (.pure (.nat 1), g)
  else if k == 1 then (.error { code := 7 }, g)
  else if k == 2 then (.canceled, g)
  else if k == 3 then (.cede, g)
  else if k == 4 then (.sleep 2, g)
  else
    let (v, g) := g.rand 3
    let (id, g) := g.add { effects := [.emit (.nat (v + 10))], out := .ret .unit }
    (.delay (.user id), g)

def genIO : Nat → Gen → IO × Gen
  | 0, g => genLeaf g
  | d + 1, g =>
    let (k, g) := g.rand 9
    if k ≤ 1 then genLeaf g
    else
      let (a, g) := genIO d g
      let (b, g) := genIO d g
      if k == 3 then (.onCancel a b, g)
      else if k == 4 then
        let (id, g) := g.add { out := .prog a }
        (.uncancelable (.user id), g)
      else if k == 5 then (.attempt a, g)
      else if k == 6 then
        let (id, g) := g.add { out := .prog b }
        (.handleErrorWith a (.user id), g)
      else if k == 7 then
        let (id, g) := g.add { out := .prog b }
        (.flatMap (.start a) (.user id), g)
      else
        let (id, g) := g.add { out := .prog b }
        (.flatMap a (.user id), g)

/-- The environment of a table, with the law lambdas at ids `lamA`, `lamB` (given as functions of
the argument). -/
def envOf (tab : Array UserResult) (lam : Nat → Val → Option UserResult) : UserEnv :=
  let f := fun (id : Nat) (a : Val) =>
    match lam id a with
    | some r => r
    | none => tab.getD (id / 2) { out := .throw { code := 0 } }
  { call := fun id a _ => f id a, callV := fun id a _ => f id a }

def wf (p : IO) : Bool := WF.progOK (Lib.idFree fun _ => false) (fun h => ([] : List Handle).contains h) p

/-- `0` equal, `1` different, `2` inconclusive. -/
def cmp (env : UserEnv) (bound : Nat) (p q : IO) : Nat :=
  if checkEqvP {} counterMaskModel env bound p q then 0
  else if checkNotEqvP {} counterMaskModel env bound p q then 1 else 2

def bound : Nat := 3000

/-- Law `onCancelAssociatesOverUncancelableBoundary`, sample `s`. -/
def law1 (s depth : Nat) : Nat × String := Id.run do
  let g : Gen := { x := next (s * 7919 + 3), tab := #[{ out := .throw { code := 0 } }] }
  let (fa, g) := genIO depth g
  let (fin, g) := genIO depth g
  let b1 := 2 * g.tab.size
  let b2 := b1 + 2
  let env := envOf g.tab fun id _ =>
    if id == b1 then some { out := .prog (IOI.onCancel fa fin) }
    else if id == b2 then some { out := .prog fa } else none
  let lhs := IOI.uncancelable (.user b1)
  let rhs := IOI.onCancel (IOI.uncancelable (.user b2)) fin
  if !(wf lhs && wf rhs && wf fa && wf fin) then return (3, "")
  let r := cmp env bound lhs rhs
  return (r, if r == 1 then s!"sample {s}: fa = {repr fa}, fin = {repr fin}" else "")

/-- Law `uncancelablePollIsIdentity`, sample `s`. -/
def law2 (s depth : Nat) : Nat × String := Id.run do
  let g : Gen := { x := next (s * 104729 + 5), tab := #[{ out := .throw { code := 0 } }] }
  let (fa, g) := genIO depth g
  let b := 2 * g.tab.size
  let env := envOf g.tab fun id a =>
    if id == b then
      match a with
      | .poll m p => some { out := .prog (.unmaskRunLoop fa m p) }
      | _ => some { out := .throw { code := 0 } }
    else none
  let lhs := IOI.uncancelable (.user b)
  if !(wf lhs && wf fa) then return (3, "")
  let r := cmp env bound lhs fa
  return (r, if r == 1 then s!"sample {s}: fa = {repr fa}" else "")

/-- Sensitivity (wrong function): `uncancelable(_ => fa)` against `fa`; a masked `canceled`
changes the outcome, so some samples must differ. -/
def wrong (s depth : Nat) : Nat × String := Id.run do
  let g : Gen := { x := next (s * 104729 + 5), tab := #[{ out := .throw { code := 0 } }] }
  let (fa, g) := genIO depth g
  let b := 2 * g.tab.size
  let env := envOf g.tab fun id _ => if id == b then some { out := .prog fa } else none
  return (cmp env bound (IOI.uncancelable (.user b)) fa, "")

end LawSmoke

open LawSmoke in
def main (args : List String) : IO UInt32 := do
  let n := (args.getD 0 "100").toNat!
  let b := (args.getD 1 "0").toNat!
  let depth := (args.getD 2 "3").toNat!
  let out (m : String) : IO Unit := do IO.println m; (← IO.getStdout).flush
  out s!"lawsmoke samples {n} base {b} depth {depth} bound {bound}"
  let mut found := 0
  for (name, law) in [("onCancelAssociatesOverUncancelableBoundary", law1),
                      ("uncancelablePollIsIdentity", law2)] do
    let mut c := #[0, 0, 0, 0]
    for s in [b:b+n] do
      let (r, msg) := law s depth
      c := c.modify r (· + 1)
      if r == 1 then
        found := found + 1
        if found ≤ 5 then out msg
    out s!"{name}: equal {c[0]!} different {c[1]!} inconclusive {c[2]!} hypFail {c[3]!}"
  let mut w := #[0, 0, 0, 0]
  for s in [b:b+(n / 10 + 1)] do
    w := w.modify (wrong s depth).1 (· + 1)
  out s!"wrong function uncancelable(_ => fa) vs fa: equal {w[0]!} different {w[1]!} inconclusive {w[2]!} (different > 0 expected)"
  out (if found == 0 then "OK: no difference" else s!"FOUND: {found} differences")
  return (if found == 0 then 0 else 1)
