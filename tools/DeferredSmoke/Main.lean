import Std.Data.HashSet
import CatsEffectInLean.Proofs.Phase8.DeferredOnce

/-!
# `dsmoke`: random search of `core.IODeferred.completeOnceWakesAll` (Phase 8, batch 8.8, track N3)

    lake exe dsmoke [runs] [base]

Each run draws (bits 16 and up of an LCG state, review batch 22 C2/C3):

* a script of 1 to 6 actions (`getter c` with `c` true in 1 of 3, `completer v` with `v` in
  `1..4`); if it has no completer, one completer is appended (the statement's hypothesis);
* a replay schedule of 60 `pick` choices (index mod 4).

The check is the statement's `Claim` on every run that stops with a result (fuel 4000). The
wrong functions `getNever`, `completeTrue`, `getZero` (`Proofs/Phase8/DeferredOnce.lean`) run on
the same inputs.

Exit codes: 1 if a run breaks the claim; 2 if a wrong function is never detected; 3 if the
schedule draw is weak.
-/

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase8.DeferredOnce
open CatsEffectInLean.Proofs.Phase8.DeferredOnce

namespace DeferredSmoke

def step (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648
def draw (x m : Nat) : Nat := (x / 65536) % m
def seedOf (i : Nat) : Nat := (i * 2654435761 + 12345) % 2147483648

def genScript (x : Nat) : List Act × Nat := Id.run do
  let mut x := step x
  let n := 1 + draw x 6
  let mut sc : Array Act := #[]
  for _ in [0:n] do
    x := step x
    if draw x 2 == 0 then
      x := step x
      sc := sc.push (.getter (draw x 3 == 0))
    else
      x := step x
      sc := sc.push (.completer (1 + draw x 4))
  let l := sc.toList
  let l := if l.any (fun a => match a with | .completer _ => true | _ => false) then l else l ++ [.completer 1]
  return (l, x)

def sched (x : Nat) (len : Nat) : List RChoice := Id.run do
  let mut x := x
  let mut cs : Array RChoice := #[]
  for _ in [0:len] do
    x := step x
    cs := cs.push (.pick (draw x 4))
  return cs.toList

def claimB (o : Obs) : Bool :=
  o.summary == .done (.succeeded .unit) &&
  (o.out.filter isWin).length == 1 &&
  o.out.all (fun e => match e with | .left a => o.out.contains (.right (.pair a (.bool true))) | _ => true)

def fuel : Nat := 4000

def main (args : List String) : IO UInt32 := do
  let n := (args[0]?.bind String.toNat?).getD 2000
  let b := (args[1]?.bind String.toNat?).getD 0
  let mut seen : Std.HashSet Nat := {}
  for s in [0:5000] do
    let m := (sched (seedOf s) 8).foldl (fun acc c => 4 * acc + (match c with | .pick k => k | _ => 0)) 0
    seen := seen.insert m
  IO.println s!"schedCheck 5000: {seen.size} distinct 8-pick patterns"
  if seen.size < 1000 then IO.println "weak schedule draw"; return 3
  let mut done := 0; let mut viol := 0; let mut scripts : Std.HashSet String := {}
  let mut wDone : Array Nat := #[0, 0, 0]; let mut wBreak : Array Nat := #[0, 0, 0]
  let mut waits := 0
  for i in [b:b+n] do
    let (sc, x) := genScript (seedOf i)
    scripts := scripts.insert (reprStr sc)
    let cs := sched (step x) 60
    match runObs {} counterMaskModel wEnv fuel cs (root sc) with
    | some o =>
      done := done + 1
      if !claimB o then
        viol := viol + 1
        IO.println s!"VIOLATION seed={i} script={reprStr sc} obs={reprStr o}"
    | none => pure ()
    for (j, dc) in [(0, getNever), (1, completeTrue), (2, getZero)] do
      match runObs {} counterMaskModel (envWith dc) fuel cs (root sc) with
      | some o =>
        wDone := wDone.modify j (· + 1)
        if !claimB o then wBreak := wBreak.modify j (· + 1)
      | none => pure ()
    -- a getter that really waited: the FIFO run with the getters first
    if sc.head? == some (.getter false) then waits := waits + 1
  IO.println s!"runs {n} (base {b}); distinct scripts {scripts.size}; scripts that start with a getter {waits}"
  IO.println s!"claim: {done} done, {viol} violations"
  IO.println s!"wrong getNever / completeTrue / getZero: done {wDone.toList}, break {wBreak.toList}"
  if viol > 0 then return 1
  if wBreak.any (· == 0) then return 2
  return 0

end DeferredSmoke

def main (args : List String) : IO UInt32 := DeferredSmoke.main args
