import Std.Data.HashSet
import CatsEffectInLean.Proofs.Phase8.ParTraverseFinalizers
import CatsEffectInLean.Model.ParTraverseFixed

/-!
# `parTraverseN` workers-finished smoke test (Phase 8, batch 8.6, track N)

Random search of `Props/Phase8/ParTraverseFinalizers.lean` (`parTraverseNWorkersFinished`,
refuted: CE-0142) on two variants on the same inputs and schedules:

* `v3.7.1`: the mirror (`Model/ParTraverse.lean`). It must break the statement in some runs
  (exit 2 if it never does: the tool would not detect the bug).
* `fixed`: the fixed twin `Model/ParTraverseFixed.lean` (in the style of the open upstream pull
  request typelevel/cats-effect#4736). It must meet the statement in every run (exit 1 if not).

On the same runs both variants are also checked against the outcome claims of the Phase 6
statements 5-7 (`Props/Phase6/ParTraverse.lean`, adapted to this harness: same bases, same
values): all bases `ok` ⇒ `Succeeded` with the values in input order; an `err` that gets a permit
and no `canc` ⇒ `Errored(e)` with a raised `e`; a `canc` that gets a permit and no `err` ⇒
`Canceled`. A violation of these by v3.7.1 or by the fixed twin is printed and gives exit 1 (a
fix that deadlocks or loses an outcome would show here).

Draws (decisions of track R/S, `wiki/methodology/phase8-search.md`): LCG
`x ↦ (1103515245 x + 12345) mod 2^31`, values from bits 16 and up (`x / 65536`), seed multiplier
2654435761. Input: `n ∈ 1..3`, length `1..6` (from 5 the supervision set is a `HashSet`), per
input 0-2 cedes and a base (`ok`, `err E3`, `err E5`, `canc`, `never`), `HashSet` order `id`,
`rev` or `rot`. Schedule: 600 choices, `preempt` when `y % 4 = 0`, else `pick ((y / 4) % 6)`;
fuel 20,000. The tool prints a coverage check first (exit 3 if weak).

`lake exe ptfinsmoke [runs] [base]` (default 2000 runs, seeds `base .. base + runs - 1`).
-/

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Model.ParTraverse
open CatsEffectInLean.Props.Phase6.ParTraverse (Base nevers)
open CatsEffectInLean.Props.Phase8.ParTraverseFinalizers
open CatsEffectInLean.Proofs.Phase8.ParTraverseFinalizers (violB)

namespace PtFinSmoke

def nx (x : Nat) : Nat := (x * 1103515245 + 12345) % 2147483648

def sched (seed len : Nat) : List PChoice := Id.run do
  let mut x := nx (seed * 2654435761 + 7)
  let mut out : Array PChoice := #[]
  for _ in [0:len] do
    x := nx x
    let y := x / 65536
    out := out.push (if y % 4 == 0 then .preempt else .pick ((y / 4) % 6))
  return out.toList

/-- Over the seeds `b .. b+n-1`: distinct preemption patterns of the first 12 choices, seeds with
no preemption in them, seeds with two preemptions in a row. -/
def schedCheck (b n : Nat) : Nat × Nat × Nat := Id.run do
  let mut seen : Std.HashSet Nat := {}
  let mut noPre := 0
  let mut twice := 0
  for s in [b:b+n] do
    let m := (sched s 12).foldl (fun acc c => 2 * acc + (match c with | .preempt => 1 | _ => 0)) 0
    seen := seen.insert m
    if m == 0 then noPre := noPre + 1
    if m &&& (m / 2) != 0 then twice := twice + 1
  return (seen.size, noPre, twice)

def bases : Array Base :=
  #[.ok (.nat 7), .err { code := 3 }, .err { code := 5 }, .canc, .never]

structure Case where
  n : Nat
  tbl : List (Nat × Base)
  ord : Nat

def drawCase (seed : Nat) : Case := Id.run do
  let mut x := nx (seed * 2654435761 + 13)
  let n := 1 + (x / 65536) % 3
  x := nx x
  let len := 1 + (x / 65536) % 6
  x := nx x
  let ord := (x / 65536) % 3
  let mut tbl : Array (Nat × Base) := #[]
  for _ in [0:len] do
    x := nx x
    let k := (x / 65536) % 3
    x := nx x
    tbl := tbl.push (k, bases.getD ((x / 65536) % bases.size) .never)
  return { n, tbl := tbl.toList, ord }

def bhOf (tbl : List (Nat × Base)) : Val → Nat × Base
  | .nat k => tbl.getD (k - 1) (0, .never)
  | _ => (0, .never)

def ordOf : Nat → (List Val → List Val → List Val)
  | 0 => fun _ xs => xs
  | 1 => fun _ xs => xs.reverse
  | _ => fun _ xs => xs.drop 1 ++ xs.take 1

def isErr : Base → Bool
  | .err _ => true
  | _ => false

def reachable (bh : Val → Nat × Base) (as : List Val) (n : Nat) (p : Base → Bool) : Bool :=
  (List.range as.length).any fun i => p (bh (as.getD i .unit)).2 && nevers bh (as.take i) < n

/-- The Phase 6 outcome claims (statements 5-7) on one stopped run; `true` if no claim applies. -/
def outcomeOK (bh : Val → Nat × Base) (as : List Val) (n : Nat) (o : Obs) : Bool :=
  let allOk := as.all fun a => match (bh a).2 with | .ok _ => true | _ => false
  let anyErr := as.any fun a => isErr (bh a).2
  let anyCanc := as.any fun a => (bh a).2 == .canc
  if allOk then
    o.summary == .done (.succeeded (listV (as.map fun a => (bh a).2.okVal)))
  else if !anyCanc && reachable bh as n isErr then
    as.any fun a => match (bh a).2 with
      | .err e => o.summary == .done (.errored e)
      | _ => false
  else if !anyErr && reachable bh as n (· == .canc) then
    o.summary == .done .canceled
  else true

structure Tally where
  stopped : Nat := 0
  done : Nat := 0
  viol : Nat := 0
  outBad : Nat := 0
  deriving Repr

def runOne (w : UserEnv → UserEnv) (c : Case) (cs : List PChoice) (t : Tally) : Tally × Option Obs :=
  let as := (List.range c.tbl.length).map fun i => Val.nat (i + 1)
  let bh := bhOf c.tbl
  let e := w (env (ordOf c.ord) (finBehaved bh))
  match runObsP {} counterMaskModel e 20000 cs (parTraverseNIO c.n as FL.body.id) with
  | some o =>
    let t := { t with stopped := t.stopped + 1 }
    let t := match o.summary with | .done _ => { t with done := t.done + 1 } | _ => t
    let t := if violB as (some o) then { t with viol := t.viol + 1 } else t
    let t := if outcomeOK bh as c.n o then t else { t with outBad := t.outBad + 1 }
    (t, some o)
  | none => (t, none)

end PtFinSmoke

open PtFinSmoke in
def main (args : List String) : IO UInt32 := do
  let runs := (args.head? >>= String.toNat?).getD 2000
  let b := (args[1]? >>= String.toNat?).getD 0
  -- coverage
  let (pats, noPre, twice) := schedCheck b (min runs 5000)
  let mut ns : Array Nat := #[0, 0, 0]
  let mut kinds : Array Nat := #[0, 0, 0, 0, 0]
  let mut hashSets := 0
  let mut errCanc := 0
  for s in [b:b+runs] do
    let c := drawCase s
    ns := ns.modify (c.n - 1) (· + 1)
    if c.tbl.length ≥ 5 then hashSets := hashSets + 1
    for (_, bs) in c.tbl do
      let i := match bs with | .ok _ => 0 | .err { code := 3, .. } => 1 | .err _ => 2 | .canc => 3 | .never => 4
      kinds := kinds.modify i (· + 1)
    if c.tbl.any (fun p => isErr p.2) && c.tbl.any (fun p => p.2 == .canc) then errCanc := errCanc + 1
  IO.println s!"coverage: preemption patterns {pats}, seeds without preemption {noPre}, two in a row {twice}; n = 1/2/3: {ns}; bases ok/E3/E5/canc/never: {kinds}; HashSet inputs {hashSets}; err and canc {errCanc}"
  if runs ≥ 200 && (pats < 100 || noPre == 0 || ns.any (· == 0) || kinds.any (· == 0) || hashSets == 0 || errCanc == 0) then
    IO.println "WEAK DRAW"
    return 3
  let mut t371 : Tally := {}
  let mut tfix : Tally := {}
  let mut shown := 0
  for s in [b:b+runs] do
    let c := drawCase s
    let cs := sched s 600
    let (t1, o1) := runOne id c cs t371
    let (t2, o2) := runOne fixedEnv c cs tfix
    if shown < 3 && t1.viol > t371.viol then
      IO.println s!"v3.7.1 violation: seed {s} n {c.n} tbl {repr c.tbl} ord {c.ord} summary {repr (o1.map (·.summary))}"
      shown := shown + 1
    if t1.outBad > t371.outBad then
      IO.println s!"v3.7.1 outcome claim broken: seed {s} n {c.n} tbl {repr c.tbl} ord {c.ord} summary {repr (o1.map (·.summary))}"
    if t2.viol > tfix.viol || t2.outBad > tfix.outBad then
      IO.println s!"FIXED TWIN broken: seed {s} n {c.n} tbl {repr c.tbl} ord {c.ord} summary {repr (o2.map (·.summary))}"
    t371 := t1
    tfix := t2
  IO.println s!"v3.7.1: {repr t371}"
  IO.println s!"fixed : {repr tfix}"
  if tfix.viol > 0 || tfix.outBad > 0 || t371.outBad > 0 then return 1
  if t371.viol == 0 then
    IO.println "NOT DETECTED: v3.7.1 met the statement in every run"
    return 2
  return 0
