import Std.Data.HashSet
import CatsEffectInLean.Proofs.Phase6.ResourceWitnessEnv
import CatsEffectInLean.Model.EnumP

/-!
# `ressmoke`: random search of the three open `Resource` statements (Phase 8 batch 8.2, track G)

`kernel.Resource.use.releaseOnce` (`useReleaseOnce`), `kernel.Resource.flatMap.releaseOrder`
(`flatMapReleaseOrder`), `kernel.Resource.eval.preservesCancelable`
(`resourceEvalPreservesCancelable`), all in `Props/Phase6/Resource.lean`. The checks of
`test/Phase6/ResourceSmoke.lean` (parts 0, 2, 3) as an executable, with a larger user table,
random inputs and random `PChoice` schedules:

* Parts 1/2 (`use`, `flatMap`): the witness environment `ResourceWitnessEnv.W` (its hypotheses
  are proven in `Proofs/Phase6/ResourceWitness.lean`) with a larger constant user table
  (`userX`): the release rest of side A (`qa`) and the use function (`f`) are drawn from it,
  `viaParent` at random, and each input runs on one random schedule (LCG; `preempt` with
  probability 1/4). `progOK` of every table program is checked (decision 58: with `WellFormed`
  the whole user-code hypothesis).
* Part 3 (`Resource.eval`): `fa` is a random closed program tree (the `lawsmoke` generator,
  user ids from index 20); `alloc` = `allocatedCase` of `Resource.eval(fa)`; the implication
  `¬ EqvP fa (unc fa) → ¬ EqvP alloc (unc alloc)` with exact sets (`checkNotEqvP`, state bound).
* Wrong functions: `use` without release (`acquire.flatMap(f)`), and the reversed nesting (FIFO
  release order) of `Proofs/Phase6/ResourceWrongFunction.lean`, on the same random schedules;
  part 3: the over-masking `Eval` of `test/Phase6/ResourceSmoke.lean`.

    lake exe ressmoke [runs] [base] [samples3] [depth3]
-/

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Resource
open CatsEffectInLean.Model.ResourceUse
open CatsEffectInLean.Props.Phase6.Resource
open CatsEffectInLean.Proofs.Phase6.ResourceWitnessEnv

namespace ResSmoke

def next (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648

/-- `userR` plus constant user code: 9 `canceled`, 11 `cede >> unit`, 12 `sleep 2 >> unit`,
13 `uncancelable(_ => canceled)`, 15 `onCancel(cede >> unit, unit)`, 16 `start(unit) >> unit`,
17 `handleErrorWith(raise, _ => canceled)`, 18 `cede >> raise`, 19 `uncancelable(_ => cede >> unit)`. -/
def userX (k : Nat) : UserResult :=
  match k with
  | 9 => { out := .prog .canceled }
  | 11 => { out := .prog (.flatMap .cede (uid 6)) }
  | 12 => { out := .prog (.flatMap (.sleep 2) (uid 6)) }
  | 13 => { out := .prog (.uncancelable (uid 9)) }
  | 15 => { out := .prog (.onCancel (.flatMap .cede (uid 6)) (.pure .unit)) }
  | 16 => { out := .prog (.flatMap (.start (.pure .unit)) (uid 6)) }
  | 17 => { out := .prog (.handleErrorWith (.error boom) (uid 9)) }
  | 18 => { out := .prog (.flatMap .cede (uid 5)) }
  | 19 => { out := .prog (.uncancelable (uid 11)) }
  | k => userR k

def table : Array Nat := #[5, 6, 9, 11, 12, 13, 15, 16, 17, 18, 19]

/-- `W` with the table `userX` and the release rest `qa` of side A (as `ResourceSmoke.WS`). -/
def WS (qa : Nat) (two withBind : Bool) : UEnv :=
  { r := { user := { call := fun k _ _ => userX k }
           bind := (W false two withBind).r.bind
           acquire := (W false two withBind).r.acquire
           release := fun k a => if k == code 1 then .ok (.flatMap (.delay (HLam.markT logCell tagRA).fn) (uid qa))
             else (W false two withBind).r.release k a }
    resOf := (W false two withBind).resOf }

/-- `progOK` of every table entry (part 0 of `ResourceSmoke`). -/
def tableOK : Bool := (List.range 40).all fun n => match (userX n).out with
  | .prog p => WF.progOK libH (fun _ => false) p
  | _ => true

def sched (seed len : Nat) : List PChoice := Id.run do
  let mut x := seed * 2654435761 + 4242
  let mut cs : Array PChoice := #[]
  for _ in [0:len] do
    x := next x
    if (x / 65536) % 4 == 0 then cs := cs.push .preempt else cs := cs.push (.pick ((x / 262144) % 3))
  return cs.toList

/-- Review batch 22, C3: the preemption draw reads bits 16 and 17 of the LCG state, the pick
reads bits 18 and up. (The old draw `x % 4 == 0` read bits 0 and 1, which have period 4: a
preemption at exactly every fourth choice, only 4 patterns.) `schedCheck n`: the number of
distinct preemption patterns of the first 12 choices over the seeds `0 .. n-1` (4096 possible),
and the number of those seeds with no preemption in the 12 choices. -/
def schedCheck (n : Nat) : Nat × Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut noPre := 0
  for s in [0:n] do
    let m := (sched s 12).foldl (fun acc c => 2 * acc + (match c with | .preempt => 1 | _ => 0)) 0
    seen := seen.insert m
    if m == 0 then noPre := noPre + 1
  return (seen.size, noPre)

def lifo (o : Obs) : Bool :=
  !((logOf o).contains tagRA && (logOf o).contains tagRB) || (logOf o).idxOf tagRB < (logOf o).idxOf tagRA

def okBoth (o : Obs) : Bool :=
  (logOf o).count tagRA == (logOf o).count tagA && (logOf o).count tagRB == (logOf o).count tagB

def isDone (o : Obs) : Bool := match o.summary with | .done _ => true | _ => false

/-- One input of parts 1/2 from seed `s`: `(qa, f, viaParent)`. -/
def inp (s : Nat) : Nat × Nat × Bool :=
  let r1 := next (s * 7919 + 1)
  let r2 := next r1
  let r3 := next r2
  (table.getD (r1 / 8 % table.size) 6, table.getD (r2 / 8 % table.size) 6, r3 / 8 % 2 == 1)

/-- The `flatMap` wrong function (reversed nesting, `ResourceWrongFunction.WR`). -/
def WRS (qa : Nat) : UEnv :=
  let U := WS qa true true
  { r := { U.r with bind := fun k x => if k == code 5 then .ok (Res.make (code 0) (code 1)) else U.r.bind k x }
    resOf := U.resOf }

/-- Parts 1/2: `(done use, viol use, done flatMap, viol flatMap, not finished, wrong use breaks,
wrong flatMap breaks)`. -/
def stats12 (b n : Nat) : Nat × Nat × Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut du := 0; let mut vu := 0; let mut df := 0; let mut vf := 0; let mut nf := 0
  let mut wu := 0; let mut wf := 0
  for s in [b:b+n] do
    let (qa, f, vp) := inp s
    let cs := sched s 400
    let U := WS qa false false
    let bodyU := withParent vp (useOf U (2 * f) (Res.make (code 0) (code 1)))
    match runObsP {} counterMaskModel (envH U bodyU) 8000 cs harness with
    | some o => if isDone o then
        du := du + 1
        if (logOf o).count tagRA != (logOf o).count tagA then vu := vu + 1
    | none => nf := nf + 1
    let U2 := WS qa true true
    let bodyF := withParent vp (useOf U2 (2 * f) ((Res.make (code 0) (code 1)).flatMap (code 4)))
    match runObsP {} counterMaskModel (envH U2 bodyF) 8000 cs harness with
    | some o => if isDone o then
        df := df + 1
        if !(okBoth o && lifo o) then vf := vf + 1
    | none => nf := nf + 1
    if s % 10 == 0 then
      -- `use` without release: `acquire.flatMap(f)`
      let bodyW := withParent vp (.flatMap (U.r.acquire (code 0)) (uid f))
      match runObsP {} counterMaskModel (envH U bodyW) 8000 cs harness with
      | some o => if isDone o && (logOf o).count tagRA != (logOf o).count tagA then wu := wu + 1
      | none => pure ()
      let UR := WRS qa
      let bodyR := withParent vp (useOf UR (2 * f) ((Res.make (code 2) (code 3)).flatMap (code 5)))
      match runObsP {} counterMaskModel (envH UR bodyR) 8000 cs harness with
      | some o => if isDone o && !(okBoth o && lifo o) then wf := wf + 1
      | none => pure ()
  return (du, vu, df, vf, nf, wu, wf)

/-! ## Part 3: `Resource.eval` keeps a cancelable `fa` cancelable -/

/-- A random closed program; the user table starts at index 20. -/
structure Gen where
  x : Nat
  tab : Array UserResult

def Gen.rand (g : Gen) (m : Nat) : Nat × Gen := let x := next g.x; ((x / 8) % m, { g with x })
def Gen.add (g : Gen) (r : UserResult) : Nat × Gen := (2 * (20 + g.tab.size), { g with tab := g.tab.push r })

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

def renvBase : REnv where
  user := { call := fun _ _ _ => { out := .throw { code := 0 } } }
  bind := fun _ _ => .error { code := 0 }
  acquire := fun _ => .pure .unit
  release := fun _ _ => .error { code := 0 }

def allocOf (fa : IO) : IO :=
  match allocatedCase renvBase (Res.evalOf fa) with
  | .ok a => a
  | .error e => .error e

def overMasked : IO := .uncancelable (uid 7)

/-- User code: 0 `_ => fa`, 1 `_ => alloc`, 6 `_ => overMasked`, 7 `_ => alloc`, 20.. the table. -/
def renvT (fa : IO) (tab : Array UserResult) : REnv :=
  { renvBase with user := { call := fun k _ _ => match k with
    | 0 => { out := .prog fa }
    | 1 => { out := .prog (allocOf fa) }
    | 6 => { out := .prog overMasked }
    | 7 => { out := .prog (allocOf fa) }
    | k => if k ≥ 20 then tab.getD (k - 20) { out := .throw { code := 0 } } else { out := .throw { code := 0 } } } }

def bound : Nat := 3000

/-- `0` premise false, `1` implication holds (premise true), `2` violation, `3` inconclusive,
`4` hypothesis failure. -/
def part3 (fa : IO) (tab : Array UserResult) (overMask : Bool) : Nat :=
  let r := renvT fa tab
  let env := r.toEnv
  let wf := fun p => WF.progOK Resource.lib (fun _ => false) p
  let alloc := if overMask then overMasked else allocOf fa
  let u2 := if overMask then 6 else 1
  let sameAlloc := match allocatedCase r (Res.evalOf fa) with
    | .ok a => a == allocOf fa
    | .error _ => false
  if !(sameAlloc && wf fa && wf alloc && wf (.uncancelable (uid 0)) && wf (.uncancelable (uid u2))) then 4
  else if checkEqvP {} counterMaskModel env bound fa (.uncancelable (uid 0)) then 0
  else if !checkNotEqvP {} counterMaskModel env bound fa (.uncancelable (uid 0)) then 3
  else if checkNotEqvP {} counterMaskModel env bound alloc (.uncancelable (uid u2)) then 1
  else if checkEqvP {} counterMaskModel env bound alloc (.uncancelable (uid u2)) then 2
  else 3

end ResSmoke

open ResSmoke in
def main (args : List String) : IO UInt32 := do
  let (pats, noPre) := schedCheck 5000
  IO.println s!"sched check (review batch 22, C3): {pats} distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); {noPre} seeds with no preemption in them"
  if pats < 500 || noPre == 0 then
    IO.println "FOUND: weak schedule draw"
    return 3
  let n := (args.getD 0 "100").toNat!
  let b := (args.getD 1 "0").toNat!
  let n3 := (args.getD 2 "100").toNat!
  let depth := (args.getD 3 "3").toNat!
  let out (m : String) : IO Unit := do IO.println m; (← IO.getStdout).flush
  out s!"ressmoke runs {n} base {b} samples3 {n3} depth3 {depth}; table progOK {tableOK}"
  let distinct := (List.range n).foldl (fun (acc : List (Nat × Nat × Bool)) k =>
    let i := inp (b + k); if acc.contains i then acc else i :: acc) []
  out s!"parts 1/2: distinct (qa, f, viaParent) inputs: {distinct.length} of {table.size * table.size * 2}"
  let r := stats12 b n
  out s!"parts 1/2 (done use, viol use, done flatMap, viol flatMap, not finished, wrong use breaks, wrong flatMap breaks (every 10th)): {repr r}"
  let mut c := #[0, 0, 0, 0, 0]
  let mut w := #[0, 0, 0, 0, 0]
  for s in [b:b+n3] do
    let g : Gen := { x := next (s * 104729 + 77), tab := #[] }
    let (fa, g) := genIO depth g
    c := c.modify (part3 fa g.tab false) (· + 1)
    w := w.modify (part3 fa g.tab true) (· + 1)
  out s!"part 3 (premise false, holds, violation, inconclusive, hypFail): {c.toList}"
  out s!"part 3 wrong function overMasked (premise false, holds, violation, inconclusive, hypFail): {w.toList} (violation > 0 expected)"
  let bad := r.2.1 + r.2.2.2.1 + c[2]! + (if tableOK then 0 else 1)
  let sens := r.2.2.2.2.2.1 > 0 && r.2.2.2.2.2.2 > 0 && w[2]! > 0
  unless sens do out "SENSITIVITY FAILED: a wrong function was not detected"
  out (if bad == 0 then "OK: no violation" else s!"FOUND: {bad} violations")
  return (if bad == 0 then (if sens then 0 else 2) else 1)
