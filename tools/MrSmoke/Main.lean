import Std.Data.HashSet
import CatsEffectInLean.Proofs.Phase7.MapRefDefs

/-!
# `mrsmoke`: random search of the two open `MapRef` statements (Phase 8 batch 8.2, track G)

`std.MapRef.seqSpec` (`mrSeqSpec`) and `std.MapRef.noLostUpdate` (`mrNoLostUpdate`),
`Props/Phase7/MapRef.lean`. Before this tool the two entries had only `#eval` checks and the
kernel witnesses. Both claims are decidable for one input and one schedule; this tool draws
random inputs (a script generator) and random `PChoice` schedules (LCG, `preempt` with
probability 1/4) and checks the conclusion of each run that stops.

* `seqSpec`: a random factory `f ≤ 8`, shard count `1..3`, initial map (distinct keys, kept only
  for factories 5, 6 as `initSt`), and a script of 1..12 random operations (all 17 operations,
  keys `0..3`, plain or `withDefaultValue`, behaviours `add`, `del`, `modAdd`, `raise`, `access`
  with no inner set or an inner set of the same key). The hypotheses `FacOK`, `cross = false`
  and `seqSpec = some` are checked per input; inputs outside the domain are counted and
  skipped.
* `noLostUpdate`: a random factory and shard count, key `0..3`, `a0 ≤ 3`, 1..5 increment uses
  (the 8 valid operations, raising or not), and parent acts: each fiber joined or canceled
  (`AllEnded` by construction), cedes at random, in random order.
* Wrong functions: `seqSpec`: the variant `vcode i w` (0 raises, 1 hangs, 2 drops, 3 doubles) of
  a random operation `i` of the script; `noLostUpdate`: variant 150 (read and write in two
  steps). Both on the same schedules; a violation is expected in many runs.

    lake exe mrsmoke [runs] [base] [fuel]
-/

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.MapRef
open CatsEffectInLean.Proofs.Phase7.MapRefDefs

namespace MrSmoke

def next (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648

structure R where
  x : Nat

def R.rand (g : R) (m : Nat) : Nat × R := let x := next g.x; ((x / 8) % (max 1 m), ⟨x⟩)

def sched (seed len : Nat) : List PChoice := Id.run do
  let mut x := seed * 2654435761 + 31337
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

/-- A value as the `Ref` sees it: `Option[V]` (`d = unit`) or `V` (`d = some dv`). -/
def rval (g : R) (d : Val) : Val × R :=
  let (a, g) := g.rand 5
  match d with
  | .unit => let (b, g) := g.rand 4; (if b == 0 then .none else .some (.nat a), g)
  | _ => (.nat a, g)

def fnOf (g : R) (mod : Bool) : Val × R :=
  let (k, g) := g.rand 6
  let (n, g) := g.rand 3
  if k == 0 then (BH.raise.fn, g)
  else if k == 1 && !mod then (BH.del.fn, g)
  else if mod then ((BH.modAdd (n + 1)).fn, g) else ((BH.add (n + 1)).fn, g)

def genOp (g : R) : SOp × R :=
  let (i, g) := g.rand 17
  let (k, g) := g.rand 4
  let (dk, g) := g.rand 3
  let (dv, g) := g.rand 3
  let d : Val := if i < 12 && dk == 0 then .some (.nat dv) else .unit
  match i with
  | 0 | 12 => (⟨i, k, d, .unit⟩, g)
  | 1 | 2 => let (a, g) := rval g d; (⟨i, k, d, a⟩, g)
  | 3 | 5 | 8 | 9 | 15 => let (f, g) := fnOf g false; (⟨i, k, d, f⟩, g)
  | 4 | 6 | 10 | 11 | 16 => let (f, g) := fnOf g true; (⟨i, k, d, f⟩, g)
  | 7 =>
    let (s, g) := rval g d
    let (inner, g) := g.rand 2
    if inner == 0 then (⟨7, k, d, .pair s .none⟩, g)
    else let (w, g) := rval g d; (⟨7, k, d, .pair s (.some (.pair (.nat k) w))⟩, g)
  | _ => let (a, g) := g.rand 5; (⟨i, k, d, .nat a⟩, g)

def genSeq (s : Nat) : Nat × Nat × List (Nat × Nat) × List SOp := Id.run do
  let mut g : R := ⟨next (s * 7919 + 101)⟩
  let (f, g1) := g.rand 9; g := g1
  let (n, g2) := g.rand 3; g := g2
  let (ni, g3) := g.rand 3; g := g3
  let mut init : List (Nat × Nat) := []
  for k in [0:ni] do
    let (a, g4) := g.rand 5; g := g4
    init := init ++ [(k, a)]
  let (len, g5) := g.rand 12; g := g5
  let mut ops : List SOp := []
  for _ in [0:len + 1] do
    let (o, g6) := genOp g; g := g6
    ops := ops ++ [o]
  return (f, n + 1, init, ops)

/-- One run: `0` holds, `1` violation, `2` did not stop in the fuel. -/
def seqRun (v f n : Nat) (init : List (Nat × Nat)) (ops : List SOp) (t : List Val) (fuel : Nat)
    (cs : List PChoice) : Nat :=
  let st := runOn envB (seqProg f n init ops v) fuel cs
  match st.halt with
  | some h => if h == .done (.succeeded .unit) && outOf st == t then 0 else 1
  | none => 2

/-- `(out of domain, holds, violations, not stopped, wrong runs, wrong breaks)`. -/
def seqStats (b n fuel : Nat) : Nat × Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut r := (0, 0, 0, 0, 0, 0)
  for s in [b:b+n] do
    let (f, sh, init, ops) := genSeq s
    let dom := decide (FacOK f sh init) && ops.all (·.cross == false)
    match (if dom then seqSpec (initSt f init) ops else none) with
    | none => r := (r.1 + 1, r.2)
    | some (t, _) =>
      let cs := sched s 600
      let c := seqRun 0 f sh init ops t fuel cs
      r := (r.1, r.2.1 + (if c == 0 then 1 else 0), r.2.2.1 + (if c == 1 then 1 else 0),
            r.2.2.2.1 + (if c == 2 then 1 else 0), r.2.2.2.2)
      if s % 5 == 0 then
        let g : R := ⟨next (s + 99)⟩
        let (j, g) := g.rand ops.length
        let (w, _) := g.rand 4
        let i := (ops.getD j ⟨0, 0, .unit, .unit⟩).i
        let wv := CatsEffectInLean.Std.MapRef.vcode i w
        -- a hang (`w = 1`) ends `blocked`: a violation too
        let c' := seqRun wv f sh init ops t fuel cs
        r := (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1 + 1, r.2.2.2.2.2 + (if c' == 1 then 1 else 0))
  return r

def genNlu (s : Nat) : Nat × Nat × Nat × Nat × List IncUse × List Act := Id.run do
  let mut g : R := ⟨next (s * 104729 + 202)⟩
  let (f, g1) := g.rand 9; g := g1
  let (n, g2) := g.rand 3; g := g2
  let (k, g3) := g.rand 4; g := g3
  let (a0, g4) := g.rand 4; g := g4
  let (nu, g5) := g.rand 5; g := g5
  let valid : Array Nat := #[3, 4, 5, 6, 8, 9, 10, 11]
  let mut us : List IncUse := []
  for _ in [0:nu + 1] do
    let (i, g6) := g.rand valid.size; g := g6
    let (rz, g7) := g.rand 5; g := g7
    us := us ++ [⟨valid.getD i 3, rz == 0⟩]
  -- each fiber: join or cancel, at a random position; cedes between
  let mut acts : Array Act := #[]
  for j in [0:us.length] do
    let (c, g8) := g.rand 4; g := g8
    let (ce, g9) := g.rand 3; g := g9
    if ce == 0 then acts := acts.push .cede
    acts := acts.push (if c == 0 then .cancel j else .join j)
  -- a random rotation of the acts
  let (rot, _) := g.rand (acts.size + 1)
  let al := acts.toList
  return (f, n + 1, k, a0, us, al.drop rot ++ al.take rot)

/-- `(hypFail, holds, violations, not stopped, wrong breaks (variant 150))`. -/
def nluStats (b n fuel : Nat) : Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut r := (0, 0, 0, 0, 0)
  for s in [b:b+n] do
    let (f, sh, k, a0, us, as) := genNlu s
    let hyp := f ≤ 8 && 1 ≤ sh && us.all (·.valid) &&
      (List.range us.length).all fun j => as.contains (.join j) || as.contains (.cancel j)
    if !hyp then r := (r.1 + 1, r.2) else
    let cs := sched s 600
    let st := runOn envN (nluProg f sh k a0 us as) fuel cs
    match st.halt with
    | none => r := (r.1, r.2.1, r.2.2.1, r.2.2.2.1 + 1, r.2.2.2.2)
    | some _ =>
      let ok := nluOk a0 us as st
      r := (r.1, r.2.1 + (if ok then 1 else 0), r.2.2.1 + (if ok then 0 else 1), r.2.2.2.1, r.2.2.2.2)
    if nluBad 150 f sh k a0 us as fuel cs then r := (r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2 + 1)
  return r

end MrSmoke

open MrSmoke in
def main (args : List String) : IO UInt32 := do
  let (pats, noPre) := schedCheck 5000
  IO.println s!"sched check (review batch 22, C3): {pats} distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); {noPre} seeds with no preemption in them"
  if pats < 500 || noPre == 0 then
    IO.println "FOUND: weak schedule draw"
    return 3
  let n := (args.getD 0 "100").toNat!
  let b := (args.getD 1 "0").toNat!
  let fuel := (args.getD 2 "3000").toNat!
  let out (m : String) : IO Unit := do IO.println m; (← IO.getStdout).flush
  out s!"mrsmoke runs {n} base {b} fuel {fuel}"
  let s1 := seqStats b n fuel
  out s!"seqSpec (out of domain, holds, violations, not stopped, wrong runs (every 5th), wrong breaks): {repr s1}"
  let s3 := nluStats b n fuel
  out s!"noLostUpdate (hypFail, holds, violations, not stopped, wrong breaks variant 150): {repr s3}"
  let bad := s1.2.2.1 + s3.1 + s3.2.2.1
  let sens := s1.2.2.2.2.2 > 0 && s3.2.2.2.2 > 0
  unless sens do out "SENSITIVITY FAILED: a wrong function was not detected"
  out (if bad == 0 then "OK: no violation" else s!"FOUND: {bad} violations or hypothesis failures")
  return (if bad == 0 then (if sens then 0 else 2) else 1)
