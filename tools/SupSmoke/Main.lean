import Std.Data.HashSet
import CatsEffectInLean.Props.Phase7.Supervisor

/-!
# `Supervisor` smoke test (Phase 7, track V)

Random inputs and random `PChoice` schedules (a fixed LCG; `preempt` with probability 1/4 at each
micro-step) for the six statements of `Props/Phase7/Supervisor.lean`, on Cats Effect v3.7.1
(variant 0) and on the wrong variants of the mirror (`Std/Supervisor.lean`, `v ≠ 0`, not Cats
Effect code). Statements 2 and 3 are checked in every state of a run (each prefix), the others in
the final state. Statement 2 is checked on its own run of the keyed program `progK` (one key per
`supervise` call, review batch 23 C2), with the same input and schedule; the tool also prints, for
the record, how often the superseded per-index form fails. Two map orders: insertion order and its reverse.

The hypotheses are evaluated (decision 53): every user program passes `WF.progOK supLib` with
`H0 = []`; the user environment `u` returns closed programs that hold no handle.

`lake exe supsmoke [runs] [base] [v0]` (default 600 runs, base 0; `v0`: v3.7.1 only, for the Phase 8
search). Exit code 1 if Cats Effect v3.7.1 violates a statement
or a hypothesis fails, or a wrong variant breaks none of its statements.
-/

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Props.Phase7.Supervisor

namespace SupSmoke

/-- User code: id 2 `_ => pure 7`, id 4 `_ => canceled`. -/
def uR (id : Nat) (a : Val) (_ : View) : UserResult :=
  match id with
  | 2 => { out := .prog (.pure (.nat 7)) }
  | 4 => { out := .prog .canceled }
  -- `IO.async_(_ => ())`: the `ContState` get, no callback (waits forever)
  | 6 => match a with
    | .cont st => { out := .prog (.contGet st) }
    | _ => { out := .throw { code := 0 } }
  | _ => { out := .throw { code := 0 } }

def u : UserEnv := { call := fun id a refs => uR id a { refs }, callV := uR }

/-- User programs: pure, cede, sleep, self-cancel, masked self-cancel, error, cede then pure, a
long sleep (a child that runs until the close). -/
def progs : Array IO :=
  #[.pure .unit, .cede, .sleep 3, .canceled, .uncancelable (.user 4), .error { code := 5 },
    .flatMap .cede (.user 2), .sleep 100000, .pure .unit, CatsEffectInLean.Model.Timeout.neverIO]

def next (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648

def sched (seed len : Nat) : List PChoice := Id.run do
  let mut x := seed * 2654435761 + 7
  let mut cs : Array PChoice := #[]
  for _ in [0:len] do
    x := next x
    if (x / 65536) % 4 == 0 then cs := cs.push .preempt else cs := cs.push (.pick ((x / 262144) % 4))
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

structure Inp where
  aw : Bool
  r : Bool
  cv : Nat
  ws : List IO
  ps : List Nat
  b : IO
  rev : Bool

/-- Review batch 22 (track R): every input value reads bits 16 and up of the LCG state
(`x / 65536`). The old draw read the low bits (`x % m`), whose period is `2^k`: two draws in a row
were coupled (for example the two list lengths `x % 4`). -/
def inp (seed : Nat) (pureOnly flat : Bool) (rOk : Bool) : Inp := Id.run do
  let mut x := next (seed * 7919 + 13)
  let aw := (x / 65536) % 2 == 0
  x := next x
  let r := rOk && (x / 65536) % 4 == 0
  x := next x
  let cv := (x / 65536) % 2
  x := next x
  let k := 1 + (x / 65536) % 3
  let mut ws : List IO := []
  let mut ps : List Nat := []
  for j in [0:k] do
    x := next x
    ws := ws ++ [if pureOnly then .pure .unit else progs.getD ((x / 65536) % progs.size) (.pure .unit)]
    x := next x
    ps := ps ++ [if flat then 0 else if (x / 65536) % 7 == 0 then late else if j == 0 then 0 else (x / 65536) % (j + 1)]
  x := next x
  let b := if pureOnly then .pure .unit else progs.getD ((x / 65536) % progs.size) (.pure .unit)
  x := next x
  return { aw, r, cv, ws, ps, b, rev := (x / 65536) % 2 == 0 }

def hoOf (rev : Bool) : List Val → List Val := if rev then List.reverse else id

def fuel : Nat := 3000

def states (env : UserEnv) (io : IO) (cs : List PChoice) : List (Sched CounterMask) := Id.run do
  let mut s : Sched CounterMask := Sched.init counterMaskModel io
  let mut out : Array (Sched CounterMask) := #[s]
  let mut c := cs
  for _ in [0:fuel] do
    match s.halt with
    | some _ => break
    | none =>
      s := s.tickP {} counterMaskModel env (c.headD (.pick 0))
      c := c.tail
      out := out.push s
  return out.toList

def hypOK (x : Inp) : Bool :=
  (x.b :: x.ws).all fun q => WF.progOK supLib (fun h => ([] : List Handle).contains h) q

def runOf (x : Inp) (i v : Nat) : List (Sched CounterMask) :=
  states (env (hoOf x.rev) x.ws x.ps x.b u) (prog x.aw x.r x.cv x.ws.length v) (sched i 400)

/-- The states of the keyed program (statement 2, review batch 23 C2). -/
def runKOf (x : Inp) (i v : Nat) : List (Sched CounterMask) :=
  states (env (hoOf x.rev) x.ws x.ps x.b u) (progK x.aw x.r x.cv x.ws.length v) (sched i 400)

/-- The number of `supervise` calls so far (keyed mode: length of `Ref` 5). -/
def calls (s : Sched CounterMask) : Nat := (lst (s.liveHeap.refs.getD 5 .unit)).length

def isDone (s : Sched CounterMask) : Bool := match s.halt with | some (.done _) => true | _ => false

def bad1 (k : Nat) (s : Sched CounterMask) : Bool := isDone s && (List.range k).any (fun j => status s j == 1)
/-- The first form of part 1 (per child index; superseded, review batch 23 C2). -/
def bad2 (k : Nat) (s : Sched CounterMask) : Bool := (List.range k).any (fun j => rejected s j == 1 && runs s j != 0)
/-- Part 1, keyed form (the registered statement): a rejected call whose child started. -/
def bad2K (s : Sched CounterMask) : Bool := (List.range (calls s)).any (fun n => rejectedC s n == 1 && runsC s n != 0)
def bad2b (ps : List Nat) (s : Sched CounterMask) : Bool :=
  s.halt == some (.done (.succeeded .unit)) &&
    (List.range ps.length).any (fun j => ps.getD j 0 == late && rejected s j != 1)
def bad7 (k : Nat) (s : Sched CounterMask) : Bool := isDone s && (List.range k).any (fun j => status s j == 2)
def bad3 (k : Nat) (s : Sched CounterMask) : Bool := (List.range k).any (fun j => runs s j > 1 || fins s j > 1)
def bad4 (k : Nat) (s : Sched CounterMask) : Bool :=
  match s.halt with
  | some (.done oc) => oc != .succeeded .unit || (List.range k).any (fun j => status s j != 2)
  | _ => false
def bad5 (s : Sched CounterMask) : Bool := s.halt == some .blocked
def bad6 (s : Sched CounterMask) : Bool := s.halt == some .blocked && (mapFibers s).any (terminated s)

/-- Violations of statements 1..6 over `n` runs of variant `v`; also hypothesis failures, done
runs, blocked runs. -/
def stats (n v : Nat) (b : Nat := 0) : Array Nat := Id.run do
  let mut c : Array Nat := Array.replicate 12 0
  for i in [b:b+n] do
    -- statements 1, 2: any input (restart allowed)
    let x := inp i false false true
    if !hypOK x then c := c.modify 6 (· + 1)
    let ss := runOf x i v
    let last := ss.getLastD (Sched.init counterMaskModel (.pure .unit))
    let k := x.ws.length
    if bad1 k last then c := c.modify 0 (· + 1)
    -- statement 2 (keyed, review batch 23 C2): its own run of `progK`, same input and schedule
    let ssK := runKOf x i v
    let lastK := ssK.getLastD (Sched.init counterMaskModel (.pure .unit))
    if ssK.any bad2K || bad2b x.ps lastK then c := c.modify 1 (· + 1)
    -- for the record: the first form (per index) on the plain run, and on the keyed run
    if ss.any (bad2 k) || bad2b x.ps last then c := c.modify 10 (· + 1)
    if ssK.any (bad2 k) then c := c.modify 11 (· + 1)
    if isDone last then c := c.modify 7 (· + 1)
    if last.halt == some .blocked then c := c.modify 8 (· + 1)
    -- statements 3, 6: no restart
    let x3 := inp (i + 100000) false false false
    let ss3 := runOf x3 i v
    let last3 := ss3.getLastD (Sched.init counterMaskModel (.pure .unit))
    if ss3.any (bad3 x3.ws.length) then c := c.modify 2 (· + 1)
    if bad6 last3 then c := c.modify 5 (· + 1)
    -- statement 4: await = true, flat, pure
    let x4 := { inp (i + 200000) true true false with aw := true }
    let last4 := (runOf x4 i v).getLastD (Sched.init counterMaskModel (.pure .unit))
    if bad4 x4.ws.length last4 then c := c.modify 3 (· + 1)
    -- statement 5: pure, no restart
    let x5 := inp (i + 300000) true false false
    let last5 := (runOf x5 i v).getLastD (Sched.init counterMaskModel (.pure .unit))
    if bad5 last5 then c := c.modify 4 (· + 1)
    -- statement 7: await = false, sleeping children
    let x7 := inp (i + 400000) true false false
    let x7 := { x7 with aw := false, ws := x7.ws.map (fun _ => .sleep (1 + i % 5)),
                        b := if i % 2 == 0 then .cede else .pure .unit }
    let last7 := (runOf x7 i v).getLastD (Sched.init counterMaskModel (.pure .unit))
    if bad7 x7.ws.length last7 then c := c.modify 9 (· + 1)
  return c

/-- Track R (Phase 8 batch 8.3): the seeds where v3.7.1 violates statement 1 or 2, with the
input and the failing part (`2a`: a rejected child started its user code, in some state; `2b`: a
late child not rejected at a `Succeeded(())` end). -/
def find12 (n b : Nat) : List String := Id.run do
  let mut out : List String := []
  for i in [b:b+n] do
    let x := inp i false false true
    let ss := runOf x i 0
    let last := ss.getLastD (Sched.init counterMaskModel (.pure .unit))
    let ssK := runKOf x i 0
    let lastK := ssK.getLastD (Sched.init counterMaskModel (.pure .unit))
    let k := x.ws.length
    let a := ssK.findIdx? bad2K
    let aOld := ss.findIdx? (bad2 k)
    let p1 := bad1 k last
    let p2b := bad2b x.ps lastK
    if p1 || a.isSome || p2b || aOld.isSome then
      out := out ++ [s!"seed {i}: s1 {p1}, 2a (keyed) at state {a}, 2b {p2b}, old per-index 2a at state {aOld}; halt {repr last.halt}; aw {x.aw} r {x.r} cv {x.cv} rev {x.rev} ps {x.ps} ws {repr x.ws} b {repr x.b}; status/runs/fins/rejected {(List.range k).map fun j => (status last j, runs last j, fins last j, rejected last j)}; keyed calls (runsC, rejectedC) {(List.range (calls lastK)).map fun n => (runsC lastK n, rejectedC lastK n)}"]
  return out

end SupSmoke

open SupSmoke in
def main (args : List String) : IO UInt32 := do
  let (pats, noPre) := schedCheck 5000
  IO.println s!"sched check (review batch 22, C3): {pats} distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); {noPre} seeds with no preemption in them"
  if pats < 500 || noPre == 0 then
    IO.println "FOUND: weak schedule draw"
    return 3
  let n := (args.head?.bind String.toNat?).getD 600
  let b := (args[1]? >>= String.toNat?).getD 0
  let mut fail := false
  if args[2]? == some "find" then
    for l in find12 n b do IO.println l
    return 0
  let s0 := stats n 0 b
  IO.println s!"v3.7.1: violations 1..6 = {s0.extract 0 6}, 7 = {s0[9]!}, hypothesis failures {s0[6]!}, done {s0[7]!}, blocked {s0[8]!} (of {n})"
  IO.println s!"statement 2, first form (per child index, superseded; not a check): plain runs {s0[10]!}, keyed runs (part 1) {s0[11]!}"
  if (s0.extract 0 7).any (· != 0) || s0[9]! != 0 then fail := true
  (← IO.getStdout).flush
  -- Phase 8 search mode (`supsmoke n b v0`): v3.7.1 only, seeds b..b+n-1
  if args[2]? == some "v0" then return if fail then 1 else 0
  -- wrong variants: the statements each must break
  let expect : List (Nat × List Nat) :=
    [(1, [3]), (2, [4]), (3, [3]), (4, [2]), (5, [3]), (6, [4]), (7, [0]), (8, [9]), (9, [1]), (10, [5]),
     (11, [0]), (12, [3])]
  for (v, need) in expect do
    let s := stats n v
    let ok := need.all fun i => s[i]! > 0
    IO.println s!"variant {v}: violations 1..6 = {s.extract 0 6}, 7 = {s[9]!} (must break {need.map fun i => if i == 9 then 7 else i + 1}): {if ok then "ok" else "MISSED"}"
    if !ok then fail := true
  return if fail then 1 else 0
