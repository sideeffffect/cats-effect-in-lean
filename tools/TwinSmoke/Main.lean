import CatsEffectInLean.Props.Phase6.Bracket
import CatsEffectInLean.Props.Phase8.GuaranteeCaseBracket
import CatsEffectInLean.Model.EnumP

/-!
# `twinsmoke`: random search of two open `EqvP` twins of the bracket mirror (Phase 8 batch 8.2, track G)

`laws.MonadCancelLaws.guaranteeIsGuaranteeCase.IO` (`guaranteeIsGuaranteeCase`) and
`core.IO.bracketFull.kernelDefaultTwin.pureUse` (`bracketFullIsKernelDefaultPureUse`), both in
`Props/Phase6/Bracket.lean`. Both sides are compared by their exact outcome sets over all
schedules with preemption (`checkEqvP` / `checkNotEqvP` of `Model/EnumP.lean`, up to a state
bound), as `lawsmoke` does. Programs are random closed trees (the generator of `lawsmoke`: leaves
pure, error, canceled, cede, sleep, emit; nodes flatMap, onCancel, uncancelable, attempt,
handleErrorWith, start).

The environment: the library closures of the mirror (`BLam`, odd ids) run `Bracket.call` with
the user table and `ioOf` (so `LibEnv` holds as in `Model/BracketExamples.lean`: the mirror calls
the user code only on user ids); the user table holds constant code (even ids). The hypotheses
`IOI.Lam.constProg` (law), `PureFn use` (twin) hold by construction; `WF.progOK` of every side
and program is checked per sample.

* Law: `fa = ioOf 0`, `fin = ioOf 1`, `k = _ => fin`.
* Twin: `acq` is `_ => a` or `poll => poll(a)` for a random tree `a`; `use` is `_ => u` (a
  pure function: no effect, no throw when called); `rel` is `_ => r`.

Wrong functions (sensitivity, every 10th sample): law: `guaranteeCase(fa)(_ => IO.unit)` (a
`guaranteeCase` that drops the finalizer) against `guarantee(fa, fin)`; twin: the same
`bracketFull` with a `use` that throws when called (the CE-0005 input, outside `PureFn`).

Phase 8 batch 8.6, track N: a third statement, `core.IO.guaranteeCase.unitBracketCase`
(`guaranteeCaseIsUnitBracketCase`, `Props/Phase8/GuaranteeCaseBracket.lean`, the Scaladoc
equivalence `IO.scala:516-518`): `io.guaranteeCase(f)` against `IO.unit.bracketCase(_ => io)((_, e) => f(e))`.
`io` is a random tree; `f` is an outcome-dependent user function: it emits the outcome it gets
when it is called, then returns a random tree; with probability 1/5 it throws when it gets
`Canceled` (`guaranteeCase` calls `f(Canceled)` when it builds its region). `rel` is the table
entry `(_, e) => f(e)` (`UFn.snd`), so `RelIsSnd` holds by construction; `use = _ => io`.
Seeds: multiplier 2654435761 (track S). Wrong function (every 10th sample): `rel = (_, _) =>
f(Canceled)` (the wrong outcome).

Phase 8 batch 8.8, track N3: a fourth statement, `core.IO.guarantee.unitBracket`
(`guaranteeIsUnitBracket`, `Props/Phase8/GuaranteeBracket.lean`, the Scaladoc equivalence
`IO.scala:490`): `io.guarantee(f)` against `IO.unit.bracket(_ => io)(_ => f)`. `io` and `f` are
random trees (`f` is an `IO` value: `ioOf 2`); `use = _ => io`, `rel = _ => f` (table entries).
Wrong function (every 10th sample): `rel = _ => IO.unit` (a `bracket` that drops `f`).

    lake exe twinsmoke [samples] [base] [depth]

Output per statement: `(equal, different, inconclusive (state bound), hypothesis failures)`.
-/

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Bracket
open CatsEffectInLean.Props.Phase6.Bracket

namespace TwinSmoke

def next (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648

/-- A user function: constant result, or `poll => poll(p)`; track N: `oc => { emit(oc); p }`
(`ocEmit p t`, throws on `Canceled` if `t`), `(_, e) => f(e)` (`snd f`), `(_, _) => f(oc)`
(`fixedOc f oc`). -/
inductive UFn where
  | const (r : UserResult)
  | pollThen (p : IO)
  | ocEmit (p : IO) (throwOnCanceled : Bool)
  | snd (f : Nat)
  | fixedOc (f : Nat) (oc : Val)

/-- The user table: index `n` is user id `2 n`. -/
structure Gen where
  x : Nat
  tab : Array UFn

def Gen.rand (g : Gen) (m : Nat) : Nat × Gen := let x := next g.x; ((x / 8) % m, { g with x })

def Gen.add (g : Gen) (r : UserResult) : Nat × Gen := (2 * g.tab.size, { g with tab := g.tab.push (.const r) })

def Gen.addFn (g : Gen) (f : UFn) : Nat × Gen := (2 * g.tab.size, { g with tab := g.tab.push f })

/-- The generator of `lawsmoke` (`tools/LawSmoke/Main.lean`). -/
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

def ucall (tab : Array UFn) (id : Nat) (a : Val) : UserResult :=
  if id % 2 == 1 then { out := .throw { code := 0 } } else
  match tab[id / 2]? with
  | some (.const r) => r
  | some (.pollThen p) =>
    match a with
    | .poll m q => { out := .prog (IO.applyPoll p m q) }
    | _ => { out := .throw { code := 0 } }
  | some (.ocEmit p t) =>
    if t && a == .ocCanceled then { effects := [.emit a], out := .throw { code := 4 } }
    else { effects := [.emit a], out := .prog p }
  | some (.snd f) =>
    match a, tab[f / 2]? with
    | .pair _ oc, some (.ocEmit p t) =>
      if t && oc == .ocCanceled then { effects := [.emit oc], out := .throw { code := 4 } }
      else { effects := [.emit oc], out := .prog p }
    | _, _ => { out := .throw { code := 0 } }
  | some (.fixedOc f oc) =>
    match tab[f / 2]? with
    | some (.ocEmit p t) =>
      if t && oc == .ocCanceled then { effects := [.emit oc], out := .throw { code := 4 } }
      else { effects := [.emit oc], out := .prog p }
    | _ => { out := .throw { code := 0 } }
  | none => { out := .throw { code := 0 } }

/-- The environment: library closures of the mirror first (as `BracketExamples.dispatch`). -/
def envOf (tab : Array UFn) (ioOf : Val → IO) : UserEnv :=
  let user : Nat → Val → View → UserResult := fun id a _ => ucall tab id a
  let f : Nat → Val → View → UserResult := fun id a v =>
    match BLam.ofId? id with
    | some l => if l.good then Bracket.call user ioOf l a v else user id a v
    | none => user id a v
  { call := fun id a refs => f id a { refs }, callV := f }

def wf (p : IO) : Bool := WF.progOK lib (fun h => ([] : List Handle).contains h) p

/-- `0` equal, `1` different, `2` inconclusive. -/
def cmp (env : UserEnv) (bound : Nat) (p q : IO) : Nat :=
  if checkEqvP {} counterMaskModel env bound p q then 0
  else if checkNotEqvP {} counterMaskModel env bound p q then 1 else 2

def bound : Nat := 3000

def ioOfPair (fa fin : IO) : Val → IO
  | .nat 0 => fa
  | .nat 1 => fin
  | _ => .error { code := 999 }

/-- Law sample `s`: `(result, wrong-function result, message)`. -/
def law (s depth : Nat) (wrongToo : Bool) : Nat × Nat × String := Id.run do
  let g : Gen := { x := next (s * 7919 + 11), tab := #[.const { out := .throw { code := 0 } }] }
  let (fa, g) := genIO depth g
  let (fin, g) := genIO depth g
  let (k, g) := g.add { out := .prog fin }
  let (k0, g) := g.add { out := .prog (.pure .unit) }
  let env := envOf g.tab (ioOfPair fa fin)
  let lhs := guaranteeIO (.ext (.nat 0)) (.ext (.nat 1))
  let rhs := guaranteeCaseIO (.ext (.nat 0)) k
  if !(wf lhs && wf rhs && wf fa && wf fin) then return (3, 3, "")
  let r := cmp env bound lhs rhs
  let w := if wrongToo then cmp env bound lhs (guaranteeCaseIO (.ext (.nat 0)) k0) else 3
  return (r, w, if r == 1 then s!"law sample {s}: fa = {repr fa}, fin = {repr fin}" else "")

/-- Twin sample `s`. -/
def twin (s depth : Nat) (wrongToo : Bool) : Nat × Nat × String := Id.run do
  let g : Gen := { x := next (s * 104729 + 13), tab := #[.const { out := .throw { code := 0 } }] }
  let (a, g) := genIO depth g
  let (u, g) := genIO depth g
  let (r, g) := genIO depth g
  let (pk, g) := g.rand 2
  let (acq, g) := if pk == 0 then g.add { out := .prog a } else g.addFn (.pollThen a)
  let (use, g) := g.add { out := .prog u }
  let (useBad, g) := g.add { out := .throw { code := 3 } }
  let (rel, g) := g.add { out := .prog r }
  let env := envOf g.tab (fun _ => .error { code := 999 })
  let lhs := bracketFullIO acq use rel
  let rhs := defaultBracketFullIO acq use rel
  if !(wf lhs && wf rhs && wf a && wf u && wf r) then return (3, 3, "")
  let c := cmp env bound lhs rhs
  let w := if wrongToo then cmp env bound (bracketFullIO acq useBad rel) (defaultBracketFullIO acq useBad rel) else 3
  return (c, w, if c == 1 then s!"twin sample {s}: acq {pk} {repr a}, use {repr u}, rel {repr r}" else "")

/-- Track N sample `s` of `guaranteeCaseIsUnitBracketCase`. -/
def gcb (s depth : Nat) (wrongToo : Bool) : Nat × Nat × String := Id.run do
  let g : Gen := { x := next (s * 2654435761 + 17), tab := #[.const { out := .throw { code := 0 } }] }
  let (io, g) := genIO depth g
  let (p, g) := genIO depth g
  let (t, g) := g.rand 5
  let (k, g) := g.addFn (.ocEmit p (t == 0))
  let (use, g) := g.add { out := .prog io }
  let (rel, g) := g.addFn (.snd k)
  let (relBad, g) := g.addFn (.fixedOc k .ocCanceled)
  let ioOf : Val → IO := fun v => if v == .nat 0 then io else if v == .nat 1 then .pure .unit else .error { code := 999 }
  let env := envOf g.tab ioOf
  let lhs := guaranteeCaseIO (.ext (.nat 0)) k
  let rhs := bracketCaseIO (.ext (.nat 1)) use rel
  -- `UserFnOK use`, `UserFnOK rel` (even ids, no captured handle); `WellFormed` of the right
  -- side as a root is never true (decision 58), see `Props/Phase8/GuaranteeCaseBracket.lean`
  let ufOK (id : Nat) : Bool := id % 2 == 0 && WF.capOK lib (fun _ => false) id
  if !(wf lhs && wf io && wf p && ufOK use && ufOK rel) then return (3, 3, "")
  let c := cmp env bound lhs rhs
  let w := if wrongToo then cmp env bound lhs (bracketCaseIO (.ext (.nat 1)) use relBad) else 3
  return (c, w, if c == 1 then s!"gcb sample {s}: io {repr io}, f {t == 0} {repr p}" else "")

/-- Track N3 sample `s` of `guaranteeIsUnitBracket`. -/
def gb (s depth : Nat) (wrongToo : Bool) : Nat × Nat × String := Id.run do
  let g : Gen := { x := next (s * 2654435761 + 29), tab := #[.const { out := .throw { code := 0 } }] }
  let (io, g) := genIO depth g
  let (fin, g) := genIO depth g
  let (use, g) := g.add { out := .prog io }
  let (rel, g) := g.add { out := .prog fin }
  let (relBad, g) := g.add { out := .prog (.pure .unit) }
  let ioOf : Val → IO := fun v =>
    if v == .nat 0 then io else if v == .nat 1 then .pure .unit else if v == .nat 2 then fin
    else .error { code := 999 }
  let env := envOf g.tab ioOf
  let lhs := guaranteeIO (.ext (.nat 0)) (.ext (.nat 2))
  let rhs := bracketIO (.ext (.nat 1)) use rel
  let ufOK (id : Nat) : Bool := id % 2 == 0 && WF.capOK lib (fun _ => false) id
  if !(wf lhs && wf io && wf fin && ufOK use && ufOK rel) then return (3, 3, "")
  let c := cmp env bound lhs rhs
  let w := if wrongToo then cmp env bound lhs (bracketIO (.ext (.nat 1)) use relBad) else 3
  return (c, w, if c == 1 then s!"gb sample {s}: io {repr io}, f {repr fin}" else "")

end TwinSmoke

open TwinSmoke in
def main (args : List String) : IO UInt32 := do
  let n := (args.getD 0 "100").toNat!
  let b := (args.getD 1 "0").toNat!
  let depth := (args.getD 2 "3").toNat!
  -- optional 4th argument: run only the family with this name
  let only := args.getD 3 ""
  let out (m : String) : IO Unit := do IO.println m; (← IO.getStdout).flush
  out s!"twinsmoke samples {n} base {b} depth {depth} bound {bound}"
  let mut found := 0
  let mut sensOK := true
  for (name, f) in [("guaranteeIsGuaranteeCase", law), ("bracketFullIsKernelDefaultPureUse", twin),
      ("guaranteeCaseIsUnitBracketCase", gcb), ("guaranteeIsUnitBracket", gb)].filter (fun p => only == "" || p.1 == only) do
    let mut c := #[0, 0, 0, 0]
    let mut w := #[0, 0, 0, 0]
    for s in [b:b+n] do
      let (r, wr, msg) := f s depth (s % 10 == 0)
      c := c.modify r (· + 1)
      if s % 10 == 0 then w := w.modify wr (· + 1)
      if r == 1 then
        found := found + 1
        if found ≤ 5 then out msg
    out s!"{name}: equal {c[0]!} different {c[1]!} inconclusive {c[2]!} hypFail {c[3]!}"
    out s!"{name} wrong function: equal {w[0]!} different {w[1]!} inconclusive {w[2]!} hypFail {w[3]!} (different > 0 expected)"
    if w[1]! == 0 then sensOK := false
  unless sensOK do out "SENSITIVITY FAILED: a wrong function was not detected"
  out (if found == 0 then "OK: no difference" else s!"FOUND: {found} differences")
  return (if found == 0 then (if sensOK then 0 else 2) else 1)
