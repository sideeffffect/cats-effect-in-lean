import Std.Data.HashSet
import CatsEffectInLean.Props.Phase7.Hotswap

/-!
# `Hotswap` smoke test (Phase 7, track H)

Random inputs and random `PChoice` schedules (a fixed LCG; `preempt` with probability 1/4) for
the six statements of `Props/Phase7/Hotswap.lean`, on Cats Effect v3.7.1 (variant 0), on the
fixed twin (variant 50) and on the battery variants 1-20 of `Std/Hotswap.lean` (not Cats Effect
code). Statement 1 is checked on every 50th prefix of a run, the others on the final state.

Two input families: general (user programs from `progs`: pure, cede, sleep, self-cancel, error,
never; fiber scripts, cancels, late ops) for statements 1, 2, 3; pure (every user program
`IO.pure(())`, no cancels for statement 5) for statements 4, 5, 6. The hypotheses are evaluated
(decision 53): `WF.progOK hsLib` with `H0 = []` for every user program, `IsPure` by shape, no
`clear` and no cancels for statement 5, one script and no late ops for statement 6.

`lake exe hssmoke [runs] [base] [v0]` (default 200 runs, base 0; `v0`: v3.7.1 only, for the Phase 8
search). Exit code 1 if v3.7.1 violates statement 1, 2, 3, 5 or 6,
a hypothesis fails, the fixed twin violates statement 4, or a battery variant breaks none of its
statements. Statement 4 violations of v3.7.1 are CE-0100 (counted, expected).
-/

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Props.Phase7.Hotswap

namespace HsSmoke

def u : UserEnv := { call := fun _ _ _ => { out := .throw { code := 0 } } }

def progs : Array IO :=
  #[.pure .unit, .cede, .sleep 3, .canceled, .error { code := 5 }, .pure (.nat 1),
    .flatMap .cede (.user 2), CatsEffectInLean.Model.Timeout.neverIO]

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
  kind : Nat
  as : List IO
  rels : List IO
  bs : List IO
  fs : List (List Op)
  cs : List Nat
  late : List Op

/-- A random input; `pure`: every user program `IO.pure(())`; `seq`: one script, no late ops,
no cancels; `noClear`: no `clear` in the scripts, no cancels.

Review batch 23 (note on `hssmoke`), track S: every value reads bits 16 and up of the LCG state
(`x / 65536`), and the seed multiplier is 2654435761. The old draw `x / 16` read bits 4 and up:
with `progs.size = 8` a user program used bits 4-6, which have period 128, so the 9 user
programs of an input were a function of `x0 mod 128` (128 distinct 9-tuples over 3000 inputs). -/
def gen (seed : Nat) (pure seq noClear : Bool) : Inp := Id.run do
  let mut x := seed * 2654435761 + 13
  let mut pick : Nat → Nat := fun _ => 0
  let mut r : Array Nat := #[]
  for _ in [0:64] do
    x := next x
    r := r.push (x / 65536)
  pick := fun i => r[i % 64]!
  let prog (i : Nat) : IO := if pure then .pure .unit else progs.getD (pick i % progs.size) (.pure .unit)
  let op (i : Nat) : Op :=
    match pick i % (if noClear then 3 else 4) with
    | 0 => .swap (pick (i + 1) % 3)
    | 1 => .get (pick (i + 1) % 3)
    | 2 => .getOpt (pick (i + 1) % 3)
    | _ => .clear
  let nf := if seq then 1 else pick 1 % 3
  let fs := (List.range nf).map fun f => (List.range (1 + pick (2 + f) % 3)).map fun k => op (10 + 5 * f + k)
  let cs := if seq || noClear then [] else (List.range (pick 5 % 2)).map fun k => pick (6 + k) % 2
  let late := if seq then [] else (List.range (pick 8 % 3)).map fun k => op (40 + k)
  return { kind := pick 0 % 4, as := [prog 20, prog 21, prog 22], rels := [prog 23, prog 24, prog 25],
           bs := [prog 26, prog 27, prog 28], fs, cs, late }

/-- Input check over the general family of the seeds `b .. b+n-1` (`gen (3 * k)`): distinct
9-tuples of user programs (`as`, `rels`, `bs`), distinct `kind`s, distinct (`as[0]`, `bs[0]`)
pairs, and inputs with 2 or more fiber scripts, a cancel, a late op. -/
def inputCheck (n b : Nat) : Nat × Nat × Nat × Nat × Nat × Nat := Id.run do
  let mut tuples : Std.HashSet String := {}
  let mut kinds : Std.HashSet Nat := {}
  let mut pairs : Std.HashSet String := {}
  let mut multi := 0
  let mut canc := 0
  let mut lates := 0
  for k in [b:b+n] do
    let g := gen (3 * k) false false false
    tuples := tuples.insert (toString (repr (g.as ++ g.rels ++ g.bs)))
    kinds := kinds.insert g.kind
    pairs := pairs.insert (toString (repr [g.as.headD (.pure .unit), g.bs.headD (.pure .unit)]))
    if g.fs.length ≥ 2 then multi := multi + 1
    if !g.cs.isEmpty then canc := canc + 1
    if !g.late.isEmpty then lates := lates + 1
  return (tuples.size, kinds.size, pairs.size, multi, canc, lates)

def wfOk (i : Inp) : Bool :=
  (i.as ++ i.rels ++ i.bs).all fun p => WF.progOK hsLib (fun h => ([] : List Handle).contains h) p

def isPureB : IO → Bool
  | .pure _ => true
  | _ => false

def runI (i : Inp) (seed fuel v : Nat) : Sched CounterMask :=
  run i.kind i.as i.rels i.bs i.fs i.cs i.late u fuel (sched seed 4000) v

def s1 (i : Inp) (seed v : Nat) : Bool :=
  (List.range 8).all fun k =>
    let s := runI i seed (50 * (k + 1)) v
    (List.range (instCount s)).all fun j => rels s j ≤ 1

def s2 (s : Sched CounterMask) : Bool :=
  match s.halt with
  | some (.done _) => (List.range (instCount s)).all fun j => rels s j == 1
  | _ => true

def s3 (s : Sched CounterMask) : Bool := !(logS s).contains (.nat 900) && !(logS s).contains (.nat 901)

def s4 (i : Inp) (s : Sched CounterMask) : Bool :=
  match s.halt with
  | some h => h == .done (.succeeded .unit) &&
      resultsOf 99 (logS s) == (runOpsOf i.kind i.late).map lateResult &&
      (List.range i.fs.length).all fun t => (resultsOf t (logS s)).all (fiberOk i.kind)
  | none => true

def s5 (s : Sched CounterMask) : Bool := !(logS s).contains (.nat 902)

def s6 (i : Inp) (s : Sched CounterMask) : Bool :=
  match s.halt with
  | some h => h == .done (.succeeded .unit) && logS s == seqLog i.kind (i.fs.headD [])
  | none => true

/-- Violations of statements 1..6 and hypothesis failures over `n` runs of each family. -/
def stats (n v : Nat) (b : Nat := 0) : Array Nat := Id.run do
  let mut c : Array Nat := Array.replicate 7 0
  for k in [b:b+n] do
    let g := gen (3 * k) false false false
    if !wfOk g then c := c.modify 6 (· + 1)
    let sg := runI g k 3000 v
    if !s1 g k v then c := c.modify 0 (· + 1)
    if !s2 sg then c := c.modify 1 (· + 1)
    if !s3 sg then c := c.modify 2 (· + 1)
    let p := gen (3 * k + 1) true false false
    if !(wfOk p && (p.as ++ p.rels ++ p.bs).all isPureB) then c := c.modify 6 (· + 1)
    if !s4 p (runI p k 3000 v) then c := c.modify 3 (· + 1)
    let q := gen (3 * k + 2) true false true
    if !s5 (runI q k 3000 v) then c := c.modify 4 (· + 1)
    let sq := gen (3 * k + 2) true true false
    if !s6 sq (runI sq k 3000 v) then c := c.modify 5 (· + 1)
  return c

end HsSmoke

open HsSmoke in
def main (args : List String) : IO UInt32 := do
  let (pats, noPre) := schedCheck 5000
  IO.println s!"sched check (review batch 22, C3): {pats} distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); {noPre} seeds with no preemption in them"
  if pats < 500 || noPre == 0 then
    IO.println "FOUND: weak schedule draw"
    return 3
  let n := (args.head?.bind String.toNat?).getD 200
  let b := (args[1]? >>= String.toNat?).getD 0
  -- track S (review batch 23 note): input check over 3000 seeds from the base
  let (tu, ki, pa, mu, ca, la) := inputCheck 3000 b
  IO.println s!"input check (track S): over 3000 general inputs: {tu} distinct 9-tuples of user programs (old draw: 128), {ki} of 4 kinds, {pa} of 64 (as[0], bs[0]) pairs; {mu} with 2 fiber scripts, {ca} with a cancel, {la} with late ops"
  if tu < 2900 || ki < 4 || pa < 64 || mu == 0 || ca == 0 || la == 0 then
    IO.println "FOUND: weak input draw"
    return 3
  let mut fail := false
  -- track R (batch 8.3): `hssmoke n b var v1 v2 ...`: only the named battery variants, seeds b..
  if args[2]? == some "var" then
    for v in (args.drop 3).filterMap String.toNat? do
      let s := stats n v b
      IO.println s!"variant {v} (runs {n}, base {b}): violations 1..6 = {s.extract 0 6}"
      (← IO.getStdout).flush
    return 0
  let s0 := stats n 0 b
  IO.println s!"v3.7.1: violations 1..6 = {s0.extract 0 6} (statement 4 = CE-0100), hypothesis failures {s0[6]!} (of {n} per family)"
  (← IO.getStdout).flush
  if s0[0]! + s0[1]! + s0[2]! + s0[4]! + s0[5]! + s0[6]! != 0 then fail := true
  -- Phase 8 search mode (`hssmoke n b v0`): v3.7.1 only, seeds b..b+n-1
  if args[2]? == some "v0" then return if fail then 1 else 0
  let t := stats n 50
  IO.println s!"fixed twin 50: violations 1..6 = {t.extract 0 6}"
  if t[3]! != 0 then fail := true
  -- battery: statement indices (0-based) each variant must break
  let expect : List (Nat × List Nat) :=
    [(1, [5]), (2, [5]), (3, [5]), (4, [5]), (5, [5]), (6, [5]), (7, [5]), (8, [5]), (9, [5]), (10, [5]),
     (11, [2]), (12, [5]), (13, [5]), (14, [5]), (15, [5]), (16, [5]), (17, [5]), (18, [5]), (19, [2]), (20, [5])]
  for (v, need) in expect do
    let s := stats n v
    let ok := need.all fun i => s[i]! > 0
    IO.println s!"variant {v}: violations 1..6 = {s.extract 0 6} (must break {need.map (· + 1)}): {if ok then "ok" else "MISSED"}"
    if !ok then fail := true
  return if fail then 1 else 0
