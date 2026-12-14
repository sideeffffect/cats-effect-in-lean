import Std.Data.HashSet
import CatsEffectInLean.Props.Phase7.CountDownLatch
import CatsEffectInLean.Props.Phase7.CyclicBarrier

/-!
# `latchsmoke`: random search for the `CountDownLatch` and `CyclicBarrier` statements (Phase 8)

The checks of `test/Phase7/LatchSmoke.lean` (same inputs, schedules, hypotheses and violation
tests) as an executable with a run count and a first run index, for larger searches
(Phase 8 batch 8.1, track E). The run index is the seed of the inputs and the schedule.

    lake exe latchsmoke [runs] [base] [v0]

`v0`: only the v3.7.1 mirror (variant 0), no wrong-function variants.
-/

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec

namespace LatchSmoke

/-- User code: id 2 `_ => pure 7`, id 4 `_ => canceled`. -/
def uR (id : Nat) (_ : Val) (_ : View) : UserResult :=
  match id with
  | 2 => { out := .prog (.pure (.nat 7)) }
  | 4 => { out := .prog .canceled }
  | _ => { out := .throw { code := 0 } }

def u : UserEnv := { call := fun id a refs => uR id a { refs }, callV := uR }

/-- A program that waits forever (the mirror's `await` selector on a new `Deferred`). -/
def nv : IO :=
  .flatMap (.map (.delay CatsEffectInLean.Std.CountDownLatch.CLam.newDeferred.fn)
    (CatsEffectInLean.Std.CountDownLatch.CLam.awaitingK 1).fn)
    CatsEffectInLean.Std.CountDownLatch.CLam.awaitSel.fn

/-- The user programs: pure, cede, sleep, self-cancel, masked self-cancel (observed at the next
`poll`), error, `cede` then pure, never. -/
def progs : Array IO :=
  #[.pure .unit, .cede, .sleep 3, .canceled, .uncancelable (.user 4), .error { code := 5 },
    .flatMap .cede (.user 2), .pure .unit, .cede]

/-- `nv` only in some runs (it blocks the run). -/
def progsNv : Array IO := progs.push nv

/-- LCG. -/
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

/-- Random inputs: a count in 1..3, two lists of 0..3 programs, a list of cancel indices. -/
structure Inp where
  k : Nat
  xs : List IO
  ys : List IO
  cancels : List Nat

/-- Review batch 22 (track R): every input value reads bits 16 and up of the LCG state
(`x / 65536`). The old draw read the low bits (`x % m`), whose period is `2^k`: two draws in a row
were coupled (for example the two list lengths `x % 4`). -/
def inp (seed : Nat) (withNv : Bool) : Inp := Id.run do
  let mut x := next (seed * 7919 + 13)
  let pool := if withNv then progsNv else progs
  let k := 1 + (x / 65536) % 3
  x := next x
  let lx := (x / 65536) % 4
  x := next x
  let ly := (x / 65536) % 4
  let mut xs : List IO := []
  for _ in [0:lx] do
    x := next x
    xs := xs ++ [pool.getD ((x / 65536) % pool.size) (.pure .unit)]
  let mut ys : List IO := []
  for _ in [0:ly] do
    x := next x
    ys := ys ++ [pool.getD ((x / 65536) % pool.size) (.pure .unit)]
  let mut cs : List Nat := []
  for i in [0:lx] do
    x := next x
    if (x / 65536) % 3 == 0 then cs := cs ++ [i]
  return { k, xs, ys, cancels := cs }

def fuel : Nat := 2500

-- Runs `b, b+1, ..., b+nR-1` (the run index is the seed).
variable (b nR : Nat)

/-- All states of a run, from the initial state (each prefix of the schedule). -/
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

/-! ## `CountDownLatch` -/

namespace C
open CatsEffectInLean.Props.Phase7.CountDownLatch

/-- One run: `(hypotheses hold, all states, final state)`. -/
def runOf (i v : Nat) : Bool × List (Sched CounterMask) :=
  let x := inp i (i % 3 == 0)
  let ok := (x.xs ++ x.ys).all fun q => WF.progOK cdlLib (fun h => ([] : List Handle).contains h) q
  (ok, states (env x.xs x.ys u) (prog x.k x.xs x.cancels v) (sched i 300))

def nOf (i : Nat) : Nat := (inp i (i % 3 == 0)).k

def bad1 (n : Nat) (s : Sched CounterMask) : Bool :=
  (List.range 4).any (fun j => status s j == 2) && started s < n
def bad2 (n : Nat) (s : Sched CounterMask) : Bool :=
  s.halt == some .blocked && n ≤ started s && (List.range 4).any (fun j => status s j == 1)
def bad3 (s : Sched CounterMask) : Bool :=
  (s.halt == some .blocked || (match s.halt with | some (.done _) => true | _ => false)) &&
    completed s != started s

/-- `(hypothesis failures, violations of 1, 2, 3, blocked runs, runs with a passed awaiter)`. -/
def stats (v : Nat) : Nat × Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut r := (0, 0, 0, 0, 0, 0)
  for i in [b:b+nR] do
    let (ok, ss) := runOf i v
    let n := nOf i
    let last := ss.getLastD (Sched.init counterMaskModel (.pure .unit))
    r := (r.1 + (if ok then 0 else 1),
          r.2.1 + (if ss.any (bad1 n) then 1 else 0),
          r.2.2.1 + (if bad2 n last then 1 else 0),
          r.2.2.2.1 + (if bad3 last then 1 else 0),
          r.2.2.2.2.1 + (if last.halt == some .blocked then 1 else 0),
          r.2.2.2.2.2 + (if (List.range 4).any (fun j => status last j == 2) then 1 else 0))
  return r

-- v3.7.1: hypotheses hold, no violation; the interesting cases occur
-- wrong functions: each violates its statement

/-! Statement 4 (`cdlAwaitCompletes`, decision 63): a done root leaves no awaiter at status 1.
Variant 8 (`await` raises) breaks it. -/
def isDone (s : Sched CounterMask) : Bool := match s.halt with | some (.done _) => true | _ => false
def bad4 (s : Sched CounterMask) : Bool :=
  match s.halt with
  | some (.done oc) => oc != .succeeded .unit || (List.range 4).any (fun j => status s j == 1)
  | _ => false
def viol4 (v : Nat) : Nat × Nat := Id.run do
  let mut r := (0, 0)
  for i in [b:b+nR] do
    let last := (runOf i v).2.getLastD (Sched.init counterMaskModel (.pure .unit))
    r := (r.1 + (if bad4 last then 1 else 0), r.2 + (if isDone last then 1 else 0))
  return r

/-! Statement 5 (`cdlNoDeadlock`, review 13): `n ≥ 1`, pure user programs, `m ≥ n` releasers,
random cancels: never blocked. Variants 5, 9, 12 (`release`, `await`, `apply` hang) break it. -/
def dlRuns (v : Nat) : Nat := Id.run do
  let mut bad := 0
  for i in [b:b+nR] do
    let n := 1 + i % 3
    let k := i % 4
    let m := n + (i / 4) % 2
    let ws := List.replicate k (.pure .unit)
    let us := List.replicate m (.pure .unit)
    let cs := (List.range k).filter (fun j => (i / 8 + j) % 3 == 0)
    let last := (states (env ws us u) (prog n ws cs v) (sched (i + 5) 300)).getLastD
      (Sched.init counterMaskModel (.pure .unit))
    if last.halt == some .blocked then bad := bad + 1
  return bad

end C

/-! ## `CyclicBarrier` -/

namespace B
open CatsEffectInLean.Props.Phase7.CyclicBarrier

def runOf (i v : Nat) (noCancel : Bool) : Bool × Inp × List (Sched CounterMask) :=
  -- no `nv` here: it uses `CountDownLatch` closures, which `cbLib` does not list
  let x := inp (i + 100000) false
  let cs := if noCancel then [] else x.cancels
  let ok := (x.xs ++ x.ys).all fun q => WF.progOK cbLib (fun h => ([] : List Handle).contains h) q
  (ok, x, states (env x.xs x.ys u) (prog (x.k + 0) x.xs x.ys cs v) (sched (i + 7) 300))

def bad1 (cap : Nat) (s : Sched CounterMask) : Bool := !(decide (passed s ≤ cap * (entered s / cap)))
def bad2 (cap : Nat) (s : Sched CounterMask) : Bool :=
  s.halt == some .blocked && (passed s % cap != 0 || !(decide (waiting s < cap)))
def bad3 (cap : Nat) (s : Sched CounterMask) : Bool := s.halt == some .blocked && !(decide (waiting s < cap))
def bad4 (cap : Nat) (s : Sched CounterMask) : Bool :=
  !(decide (passed s ≤ cap * ((entered s - canceledIn s) / cap)))

/-- Statements 1 and 2 (no program cancel): `(hyp failures, viol 1, viol 2, blocked, trips)`. -/
def stats12 (v : Nat) : Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut r := (0, 0, 0, 0, 0)
  for i in [b:b+nR] do
    let (ok, x, ss) := runOf i v true
    let last := ss.getLastD (Sched.init counterMaskModel (.pure .unit))
    r := (r.1 + (if ok then 0 else 1),
          r.2.1 + (if ss.any (bad1 x.k) then 1 else 0),
          r.2.2.1 + (if bad2 x.k last then 1 else 0),
          r.2.2.2.1 + (if last.halt == some .blocked then 1 else 0),
          r.2.2.2.2 + (if passed last > 0 then 1 else 0))
  return r

/-- Statements 3 and 4 (program cancels): `(hyp failures, viol 3, viol 4 (where as.length < cap),
runs where 4 applies, runs with a canceled waiter)`. -/
def stats34 (v : Nat) : Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut r := (0, 0, 0, 0, 0)
  for i in [b:b+nR] do
    let (ok, x, ss) := runOf i v false
    let last := ss.getLastD (Sched.init counterMaskModel (.pure .unit))
    let app4 := x.xs.length < x.k
    r := (r.1 + (if ok then 0 else 1),
          r.2.1 + (if bad3 x.k last then 1 else 0),
          r.2.2.1 + (if app4 && ss.any (bad4 x.k) then 1 else 0),
          r.2.2.2.1 + (if app4 then 1 else 0),
          r.2.2.2.2 + (if canceledIn last > 0 then 1 else 0))
  return r

-- wrong functions

/-! Two input shapes with many schedules, for the cancel races (random inputs rarely hit them):
`race`: `cap = 2`, two group A awaiters, cancel A0, two group B awaiters (statement 3; the
no-epoch-check variant 3 hangs when A1 trips before A0's cleanup runs); `removal`: `cap = 2`, one
group A awaiter, cancel A0, one group B awaiter (statement 4, `as.length < cap`; variant 2 lets
B0 trip alone). -/

/-- Schedules for the shapes: FIFO for `i % 40` micro-steps, a preemption of the root, then (in
every second block of 40 runs) 40 FIFO micro-steps, then a random schedule. The cancel must land
while A0 waits; that window is narrow (FIFO prefix of 9 or 10 steps), so pure random schedules
rarely hit it. -/
def shapeSched (i : Nat) : List PChoice :=
  List.replicate (i % 40) (.pick 0) ++ [.preempt] ++ List.replicate (40 * ((i / 40) % 2)) (.pick 0) ++
    sched (i + 31) 200

def shapeRuns (as bs : List IO) (v : Nat) : List (List (Sched CounterMask)) :=
  (List.range' b nR).map fun i => states (env as bs u) (prog 2 as bs [0] v) (shapeSched i)

def raceViol (v : Nat) : Nat :=
  ((shapeRuns b nR [.pure .unit, .pure .unit] [.pure .unit, .pure .unit] v).filter
    (fun ss => bad3 2 (ss.getLastD (Sched.init counterMaskModel (.pure .unit))))).length
def removalViol (v : Nat) : Nat :=
  ((shapeRuns b nR [.pure .unit] [.pure .unit] v).filter (fun ss => ss.any (bad4 2))).length
def removalCanceled : Nat :=
  ((shapeRuns b nR [.pure .unit] [.pure .unit] 0).filter
    (fun ss => canceledIn (ss.getLastD (Sched.init counterMaskModel (.pure .unit))) > 0)).length


/-! Statement 5 (`cbAwaitCompletes`, decision 63): a done root leaves `waiting = 0`. Variant 5
(`await` raises) breaks it. -/
def isDone (s : Sched CounterMask) : Bool := match s.halt with | some (.done _) => true | _ => false
def viol5 (v : Nat) : Nat × Nat := Id.run do
  let mut r := (0, 0)
  for i in [b:b+nR] do
    let (_, x, ss) := runOf i v false
    let last := ss.getLastD (Sched.init counterMaskModel (.pure .unit))
    let bad : Bool := match last.halt with
      | some (.done oc) => (if 1 ≤ x.k then oc != .succeeded .unit else false) || waiting last != 0
      | _ => false
    r := (r.1 + (if bad then 1 else 0), r.2 + (if isDone last then 1 else 0))
  return r

/-! Statement 6 (`cbNoDeadlock`, review 13): `cap * g` pure awaiters, no cancels: never blocked.
Variants 6, 10 (`await`, `apply` hang) break it. -/
def dlRuns (v : Nat) : Nat := Id.run do
  let mut bad := 0
  for i in [b:b+nR] do
    let cap := 1 + i % 3
    let g := (i / 3) % 3
    let as := List.replicate (cap * g) (.pure .unit)
    let last := (states (env as [] u) (prog cap as [] [] v) (sched (i + 9) 300)).getLastD
      (Sched.init counterMaskModel (.pure .unit))
    if last.halt == some .blocked then bad := bad + 1
  return bad

end B

end LatchSmoke

open LatchSmoke in
def main (args : List String) : IO UInt32 := do
  let (pats, noPre) := schedCheck 5000
  IO.println s!"sched check (review batch 22, C3): {pats} distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); {noPre} seeds with no preemption in them"
  if pats < 500 || noPre == 0 then
    IO.println "FOUND: weak schedule draw"
    return 3
  let nR := (args.getD 0 "100").toNat!
  let b := (args.getD 1 "0").toNat!
  let only0 := args.contains "v0"
  let out (m : String) : IO Unit := do IO.println m; (← IO.getStdout).flush
  out s!"latchsmoke runs {nR} base {b}"
  let c0 := C.stats b nR 0
  out s!"CDL stats v0 (hypFail, viol1 awaitNotEarly, viol2 noLostWakeup, viol3 releaseTotal, blocked, passed): {repr c0}"
  let c4 := C.viol4 b nR 0
  out s!"CDL awaitCompletes v0 (viol, done): {repr c4}"
  let cd := C.dlRuns b nR 0
  out s!"CDL noDeadlock v0 blocked: {cd}"
  let b12 := B.stats12 b nR 0
  out s!"CB stats12 v0 (hypFail, viol noEarlyTrip, viol exactGenerations, blocked, trips): {repr b12}"
  let b34 := B.stats34 b nR 0
  out s!"CB stats34 v0 (hypFail, viol cancelNoHang, viol cancelRemoved, app, canceled): {repr b34}"
  let sh := (B.raceViol b nR 0, B.removalViol b nR 0, B.removalCanceled b nR)
  out s!"CB shapes v0 (raceViol, removalViol, removalCanceled): {repr sh}"
  let b5 := B.viol5 b nR 0
  out s!"CB awaitCompletes v0 (viol, done): {repr b5}"
  let bd := B.dlRuns b nR 0
  out s!"CB noDeadlock v0 blocked: {bd}"
  let bad := c0.1 + c0.2.1 + c0.2.2.1 + c0.2.2.2.1 + c4.1 + cd + b12.1 + b12.2.1 + b12.2.2.1 +
    b34.1 + b34.2.1 + b34.2.2.1 + sh.1 + sh.2.1 + b5.1 + bd
  unless only0 do
    out s!"wrong functions: CDL v1 {(C.stats b nR 1).2.1} v2 {(C.stats b nR 2).2.2.1} v3 {(C.stats b nR 3).2.2.2.1} v8 {(C.viol4 b nR 8).1} v5 {C.dlRuns b nR 5}; CB v1 {(B.stats12 b nR 1).2.1} v4 {(B.stats12 b nR 4).2.2.1} v2 {(B.stats34 b nR 2).2.2.1} race v3 {B.raceViol b nR 3} v5 {(B.viol5 b nR 5).1} v6 {B.dlRuns b nR 6}"
  out (if bad == 0 then "OK: no violation and no hypothesis failure (v0)" else s!"FOUND: {bad} violations or hypothesis failures (v0)")
  return (if bad == 0 then 0 else 1)

