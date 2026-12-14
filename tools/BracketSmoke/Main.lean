import Std.Data.HashSet
import CatsEffectInLean.Props.Phase8.PollInFinalizer
import CatsEffectInLean.Model.EnumP

/-!
# `bracketsmoke`: random search of the `guarantee`/`bracket` finalizer claims (Phase 8, track E)

The harness of decision 54 (`Props/Phase6/Bracket.lean`: child fiber, the parent cancels it at a
random point and joins) with random user code and random `PChoice` schedules (LCG; `preempt` when bits 16 and 17 of the state are 0, about
1 in 4; review batch 22, C3). Claims: `guaranteeFinalizerOnce` (g = 1) and `bracketReleaseOnce` (g = 0), on
runs whose root is done. `test/Phase6/BracketSmokeParent.lean` checks 18 fixed inputs on exact
outcome sets; this tool draws many inputs from a larger pool, with nesting.

Modes: `nopoll`: user code never applies a `poll` (the hypothesis `UserNoPoll` of
`core.IO.guarantee.finalizerOnce.noPoll` / `core.IO.bracket.releaseOnce.noPoll`; checked per
table entry). `poll`: the pool also has code that applies its `poll` in the body (ordinary) and
in a finalizer (CE-0140); violations are expected there (sensitivity check). `bodypoll` (review
batch 21, C5): the middle class that `UserNoPoll` excludes: the body (`use` / `fa`, user function
`x`) comes from pool 1..11 and 14 (14 = `uncancelable(poll => poll(cede >> canceled))`, a `poll`
applied in a body), the finalizer (`rel` / `fin`, user function `y`) from pool 1..11 only (no
`poll` at all). So user code applies a `poll` only in a body, never in a finalizer.

    lake exe bracketsmoke [runs] [base] [nopoll|poll|bodypoll]

The user table is constant code (it ignores the view; poll users only forward their `poll`), so
`CallOK` and `PollOpaque` hold as in `Proofs/Phase8/PollInFinalizer.lean`; `progOK` of `a0` is
checked per run. Wrong functions `g = 2` (no release) and `g = 3` (no finalizer) are counted.
-/

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Bracket
open CatsEffectInLean.Props.Phase6.Bracket
open CatsEffectInLean.Props.Phase8.PollInFinalizer

namespace BracketSmoke

/-- User code (even ids `2 n`). Constant except 13 and 15, which apply the `poll` they get. -/
def sR (wp : Bool) (n : Nat) (arg : Val) : UserResult :=
  match n, arg with
  | 1, _ => { out := .prog .cede }
  | 2, _ => { out := .prog (.pure .unit) }
  | 3, _ => { out := .prog (.error { code := 7 }) }
  | 4, _ => { out := .prog .canceled }
  | 5, _ => { out := .prog (.flatMap .cede (.user 8)) }
  | 6, _ => { out := .prog (.uncancelable (.user 4)) }
  | 7, _ => { out := .prog (.onCancel .cede (.pure .unit)) }
  | 8, _ => { out := .prog (.flatMap (.sleep 3) (.user 4)) }
  | 9, _ => { out := .prog (.handleErrorWith (.error { code := 8 }) (.user 4)) }
  | 10, _ => { out := .prog (.uncancelable (.user 8)) }
  | 11, _ => { out := .prog (.onCancel (.flatMap .cede (.user 2)) (.error { code := 9 })) }
  | 12, _ => { out := .prog (.uncancelable (.user 26)) }
  | 13, .poll m p => if !wp then { out := .throw { code := 0 } } else { out := .prog (.onCancel (IO.applyPoll .canceled m p) (IO.applyPoll (.pure .unit) m p)) }
  | 14, _ => { out := .prog (.uncancelable (.user 30)) }
  | 15, .poll m p => if !wp then { out := .throw { code := 0 } } else { out := .prog (IO.applyPoll (.flatMap .cede (.user 4)) m p) }
  | _, _ => { out := .throw { code := 0 } }

def su (wp : Bool) : UserEnv where
  call id arg _ := sR wp (id / 2) arg
  callV id arg _ := sR wp (id / 2) arg

/-- Ids that user code of the pool may be (`n` in 1..11 no poll; 12, 14 apply a poll). -/
def poolNoPoll : Array Nat := #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def poolPoll : Array Nat := poolNoPoll ++ #[12, 14, 12, 14]
/-- `bodypoll`: the body pool (14 four times, so about a quarter of the bodies apply a `poll`). -/
def poolBody : Array Nat := poolNoPoll ++ #[14, 14, 14, 14]

/-- `UserNoPoll` on the table (all entries; the others throw), decided by calling each entry with
a `poll` argument (only 13 and 15 use their argument). -/
def noPollOn (wp : Bool) : Bool :=
  (List.range 40).all fun n => match (sR wp n (.poll 1 0)).out with
    | .prog p => !hasUnmask p
    | _ => true

def acqs : Array IO := #[.pure (.nat 5), .flatMap .cede (.user 4), .error { code := 9 }, .canceled,
  .flatMap (.sleep 2) (.user 4), .uncancelable (.user 4)]

def next (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648

def sched (seed len : Nat) : List PChoice := Id.run do
  let mut x := seed * 2654435761 + 99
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

structure Inp where
  g : Nat
  a0 : IO
  x : Nat
  y : Nat

/-- A random input. Review batch 22, C2: every value reads bits 16 and up of the LCG state
(`r / 65536`). The old draw read the low bits (`r % 2`, then `next r % 6`): the low bit
alternates, so for `g = 0` the acquire index was always odd and acquires 0 (`pure(5)`),
2 (`error(9)`) and 4 (`sleep(2) >> …`) were never drawn. -/
def inp (seed : Nat) (pool : Array Nat) (finPool : Array Nat := pool) : Inp := Id.run do
  let mut r := next (seed * 7919 + 17)
  let g := (r / 65536) % 2
  r := next r
  let a0 := acqs.getD ((r / 65536) % acqs.size) (.pure .unit)
  r := next r
  let x := 2 * pool.getD ((r / 65536) % pool.size) 2
  r := next r
  let y := 2 * finPool.getD ((r / 65536) % finPool.size) 2
  return { g, a0 := if g == 0 then a0 else .pure .unit, x, y }

def done (o : Obs) : Bool := match o.summary with | .done _ => true | _ => false
def relClaim (o : Obs) : Bool := !done o || count o 1 == count o 0
def finClaim (o : Obs) : Bool := !done o || (count o 1 ≤ 1 && count o 0 ≤ count o 1)

def obsOf (wp : Bool) (i : Inp) (g : Nat) (seed : Nat) : Option Obs :=
  runObsP {} counterMaskModel (henv i.a0 (su wp)) 20000 (sched seed 400) (harness g i.x i.y)

/-- `(hyp failures, done, violations, not finished in fuel, wrong-function breaks)`. `body`:
the `bodypoll` pools (needs `wp`). -/
def stats (b n : Nat) (wp : Bool) (body : Bool := false) : Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut r := (0, 0, 0, 0, 0)
  for s in [b:b+n] do
    let i := if body then inp s poolBody poolNoPoll else inp s (if wp then poolPoll else poolNoPoll)
    let hyp := WF.progOK Bracket.lib (fun h => ([] : List Handle).contains h) i.a0
    let claim := if i.g == 0 then relClaim else finClaim
    match obsOf wp i i.g s with
    | none => r := (r.1, r.2.1, r.2.2.1, r.2.2.2.1 + 1, r.2.2.2.2)
    | some o =>
      r := (r.1 + (if hyp then 0 else 1), r.2.1 + (if done o then 1 else 0),
            r.2.2.1 + (if claim o then 0 else 1), r.2.2.2.1, r.2.2.2.2)
    if s % 10 == 0 then
      match obsOf wp i (i.g + 2) s with
      | some o => if !claim o then r := (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2 + 1)
      | none => pure ()
  return r

end BracketSmoke

open BracketSmoke in
def main (args : List String) : IO UInt32 := do
  let (pats, noPre) := schedCheck 5000
  IO.println s!"sched check (review batch 22, C3): {pats} distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); {noPre} seeds with no preemption in them"
  if pats < 500 || noPre == 0 then
    IO.println "FOUND: weak schedule draw"
    return 3
  let n := (args.getD 0 "100").toNat!
  let b := (args.getD 1 "0").toNat!
  let mode := args.getD 2 "nopoll"
  let body := mode == "bodypoll"
  let wp := mode == "poll" || body
  let out (m : String) : IO Unit := do IO.println m; (← IO.getStdout).flush
  out s!"bracketsmoke runs {n} base {b} mode {mode} UserNoPoll(table) {noPollOn wp}"
  if body then
    -- the finalizer pool applies no `poll`; the body pool does (entry 14)
    let finNoPoll := poolNoPoll.all fun k => match (sR wp k (.poll 1 0)).out with
      | .prog p => !hasUnmask p
      | _ => true
    let bodyPoll := (sR wp 15 (.poll 1 0)).out matches .prog _
    out s!"bodypoll: finalizer pool applies no poll {finNoPoll}; body pool applies a poll (14 -> 15) {bodyPoll}"
  -- Review batch 22, C2: the inputs drawn in this run, in every mode. Key: (g, acquire index
  -- (99 for g = 1), use/fa, rel/fin).
  let inpOf (s : Nat) : Inp := if body then inp s poolBody poolNoPoll else inp s (if wp then poolPoll else poolNoPoll)
  let keyOf (i : Inp) : Nat × Nat × Nat × Nat :=
    (i.g, if i.g == 0 then (acqs.toList.findIdx? (· == i.a0)).getD 98 else 99, i.x, i.y)
  let mut seen : Std.HashSet (Nat × Nat × Nat × Nat) := {}
  let mut runsA : Array Nat := Array.replicate 7 0
  for k in [0:n] do
    let key := keyOf (inpOf (b + k))
    seen := seen.insert key
    let a := if key.1 == 1 then 6 else key.2.1
    runsA := runsA.modify a (· + 1)
  let distA : Array Nat := (Array.range 7).map fun a =>
    (seen.toList.filter fun key => (if key.1 == 1 then 6 else key.2.1) == a).length
  let ps := if body then poolBody.toList.eraseDups.length else (if wp then poolPoll else poolNoPoll).toList.eraseDups.length
  let fs := if body then poolNoPoll.size else ps
  out s!"inputs drawn: {seen.size} distinct (space {(6 + 1) * ps * fs}: g = 0: 6 acquires x {ps} x {fs}, g = 1: {ps} x {fs})"
  out s!"g = 0 (bracket), per acquire 0..5 (pure, cede>>, error, canceled, sleep>>, uncancelable): runs {runsA.extract 0 6}, distinct inputs {distA.extract 0 6}"
  out s!"g = 1 (guarantee): runs {runsA[6]!}, distinct inputs {distA[6]!}"
  if body then
    let bodyPollDistinct := (seen.toList.filter fun key => key.2.2.1 == 28).length
    out s!"bodypoll: distinct inputs with a poll in the body (use/fa = entry 14): {bodyPollDistinct} (space {7 * 11})"
  if distA.extract 0 6 |>.any (· == 0) then
    out "FOUND: an acquire program is never drawn"
    return 3
  let r := stats b n wp body
  out s!"(hypFail, done, violations, out of fuel, wrong-function breaks (every 10th run)): {repr r}"
  let bad := r.1 + r.2.2.1
  out (if bad == 0 then "OK: no violation" else s!"FOUND: {bad} violations or hypothesis failures")
  return (if bad == 0 then 0 else 1)
