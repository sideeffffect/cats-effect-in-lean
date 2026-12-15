import Std.Data.HashSet
import CatsEffectInLean.Proofs.Phase8.TimeoutUncancelable

/-!
# `tosmoke`: random search of `core.IO.timeoutTo.uncancelableNoFallback(.pos)` (Phase 8, track N2)

    lake exe tosmoke [runs] [base]

Each run draws (all draws from bits 16 and up of an LCG state, review batch 22 C2/C3):

* a random closed body (depth <= 3) from `pure`, `error`, `canceled`, `cede`, `sleep 1..6`,
  `IO.never`, `onCancel`, `attempt`, `start`, `racePair`, and `flatMap` with the user functions
  `_ => sleep 2`, `_ => canceled`, `_ => unit` (even ids 4, 6, 8; id 2 is `_ => body`);
* a duration `d` in `0..3` (`d = 0` is the CE-0143 input class);
* a replay schedule of 40 `pick` choices (index from bits 16 and up, mod 3).

The root is `root 2 d` of `Props/Phase8/TimeoutUncancelable.lean`; the check is the statement's
conclusion (token `0`) on every run that stops with a result (fuel 1500). The tool also runs the
wrong `timeoutTo` (`wrongCall`, fallback without `f.cancel *> f.join`) on the same inputs with
`d > 0`.

Exit codes: 1 if a run with `d > 0` breaks the open statement; 2 if the wrong function is never
detected or `d = 0` never shows CE-0143 (no sensitivity); 3 if the schedule draw is weak.
-/

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Props.Phase8.TimeoutUncancelable
open CatsEffectInLean.Proofs.Phase8.TimeoutUncancelable

namespace TimeoutSmoke

def uR (body : IO) : Nat → UserResult
  | 1 => { out := .prog body }
  | 2 => { out := .prog (.sleep 2) }
  | 3 => { out := .prog .canceled }
  | 4 => { out := .prog (.pure .unit) }
  | _ => { out := .throw { code := 0 } }

def disp (tcall : Timeout.TLam → Val → View → UserResult) (body : IO) (id : Nat) (a : Val)
    (v : View) : UserResult :=
  if id % 2 == 0 then uR body (id / 2) else dispWith tcall body id a v

def env (tcall : Timeout.TLam → Val → View → UserResult) (body : IO) : UserEnv where
  call id a refs := disp tcall body id a { refs }
  callV := disp tcall body

def step (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648
def draw (x m : Nat) : Nat := (x / 65536) % m

/-- A random leaf. -/
def leaf (x : Nat) : IO :=
  let r := draw x 7
  if r == 0 then .pure .unit else if r == 1 then .error { code := 5 } else if r == 2 then .canceled
  else if r == 3 then .cede else if r == 4 then .sleep (1 + draw (step x) 6)
  else if r == 5 then Timeout.neverIO else .flatMap .cede (.user 8)

/-- A random closed body; returns the body and the new state. -/
def genBody : Nat → Nat → IO × Nat
  | 0, x => (leaf (step x), step (step x))
  | d + 1, x =>
    let x := step x
    let r := draw x 9
    let (a, x1) := genBody d x
    let (c, x2) := genBody d x1
    if r == 0 then (.onCancel a c, x2)
    else if r == 1 then (.attempt a, x1)
    else if r == 2 then (.start a, x1)
    else if r == 3 then (.racePair a c, x2)
    else if r == 4 then (.flatMap a (.user 4), x1)
    else if r == 5 then (.flatMap a (.user 6), x1)
    else if r == 6 then (.flatMap a (.user 8), x1)
    else (leaf x, step x)

def sched (x : Nat) (len : Nat) : List RChoice := Id.run do
  let mut x := x
  let mut cs : Array RChoice := #[]
  for _ in [0:len] do
    x := step x
    cs := cs.push (.pick (draw x 3))
  return cs.toList

def seedOf (i : Nat) : Nat := (i * 2654435761 + 12345) % 2147483648

/-- Distinct patterns of the first 8 picks over `n` seeds, and seeds with only `pick 0`. -/
def schedCheck (n : Nat) : Nat × Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut fifo := 0
  for s in [0:n] do
    let m := (sched (seedOf s) 8).foldl (fun acc c => 3 * acc + (match c with | .pick k => k | _ => 0)) 0
    seen := seen.insert m
    if m == 0 then fifo := fifo + 1
  return (seen.size, fifo)

def fuel : Nat := 1500

def tokenOk (o : Obs) : Bool := o.refs[0]? == some (.nat 0)

def main (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind String.toNat?).getD 2000
  let b := (args[1]?.bind String.toNat?).getD 0
  let (pats, fifo) := schedCheck 5000
  IO.println s!"schedCheck 5000: {pats} distinct 8-pick patterns, {fifo} all-zero seeds"
  if pats < 500 || fifo == 0 then
    IO.println "weak schedule draw"; return 3
  let mut done0 := 0; let mut viol0 := 0; let mut donePos := 0; let mut violPos := 0
  let mut wrongPos := 0; let mut wrongDone := 0; let mut bodies : Std.HashSet String := {}
  let mut ds : Array Nat := #[0, 0, 0, 0]
  for i in [b:b+n] do
    let x := seedOf i
    let (body, x) := genBody (draw (step x) 4) (step (step x))
    let d := draw (step x) 4
    ds := ds.modify d (· + 1)
    bodies := bodies.insert (reprStr body)
    let cs := sched (step (step x)) 40
    if !(WF.progOK tlib (fun _ => false) (root 2 d)) then continue
    match runObs {} counterMaskModel (env (Timeout.call srcIO) body) fuel cs (root 2 d) with
    | some o =>
      if d == 0 then
        done0 := done0 + 1
        if !tokenOk o then viol0 := viol0 + 1
      else
        donePos := donePos + 1
        if !tokenOk o then
          violPos := violPos + 1
          IO.println s!"VIOLATION d={d} seed={i} body={reprStr body}"
    | none => pure ()
    if d > 0 then
      match runObs {} counterMaskModel (env wrongCall body) fuel cs (root 2 d) with
      | some o => wrongDone := wrongDone + 1; if !tokenOk o then wrongPos := wrongPos + 1
      | none => pure ()
  IO.println s!"runs {n} (base {b}); distinct bodies {bodies.size}; d = 0..3 drawn {ds.toList}"
  IO.println s!"d = 0 (CE-0143 class): {done0} done, {viol0} fallback evaluated"
  IO.println s!"d > 0 (open entry): {donePos} done, {violPos} violations"
  IO.println s!"wrong timeoutTo (no cancel/join), d > 0: {wrongDone} done, {wrongPos} break"
  if violPos > 0 then return 1
  if wrongPos == 0 || viol0 == 0 then return 2
  return 0

end TimeoutSmoke

def main (args : List String) : IO UInt32 := TimeoutSmoke.main args
