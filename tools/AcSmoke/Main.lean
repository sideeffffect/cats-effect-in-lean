import CatsEffectInLean.Proofs.Phase7.AtomicCellDefs

/-!
# `AtomicCell` smoke test (Phase 7, track A)

Random inputs and random `PChoice` schedules (a fixed LCG; `preempt` with probability 1/4, a random
`pick` otherwise) for the four statements of `Props/Phase7/AtomicCell.lean`, on Cats Effect v3.7.1
(variant 0) and on the wrong variants of the mirror (`Std/AtomicCell.lean`, `v ≠ 0`, not Cats
Effect code).

* `acSeqSpec`: random scripts (1-5 operations of every kind, behaviours that succeed or raise,
  effects that cede), both implementations, both factories: the hypothesis (`seqSpec` defined) is
  evaluated; a halted run must end as specified.
* `acNoLostUpdate`: random increment uses (succeed, raise, self-cancel; readers), random acts that
  end every fiber (`AllEnded`, evaluated); the conclusion (`nluOk` and the reader order) on every
  halted run.
* `acExclusive`: random uses (`counted` effects with `g0` (raises after `enter`) or `gl` (several
  run-loop iterations), plain ops, readers), random cancels; user code `u0` (`UserOK u0` is a
  theorem); `highest ≤ 1` in the final state (the counter is monotone).
* `acTwin`: the same programs on `AsyncImpl` and `ConcurrentImpl`, FIFO schedule: printed only
  (a sampled difference is not a counterexample: the other side may reach it with another schedule).

`lake exe acsmoke [runs] [base] [v0]` (default 300 runs, base 0; `v0`: v3.7.1 only, for the Phase 8
search). Exit code 1 if Cats Effect v3.7.1 violates a statement or a
wrong variant of the battery breaks none of the sampled runs.
-/

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.AtomicCell
open CatsEffectInLean.Proofs.Phase7.AtomicCellDefs
open CatsEffectInLean.Std.AtomicCell (AL vcode)

namespace AcSmoke

/-- A fixed LCG. -/
structure Rng where
  s : Nat

def Rng.next (r : Rng) (n : Nat) : Nat × Rng :=
  let s := (r.s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
  ((s / 65536) % (max n 1), ⟨s⟩)

def f (b : BH) : Val := .fn b.id

/-- A random operation of a script. -/
def randOp (r : Rng) : SOp × Rng := Id.run do
  let (i, r) := r.next 11
  let (j, r) := r.next 3
  let (n, r) := r.next 4
  let (ok, r) := r.next 4
  let raise := ok == 0
  let o : SOp :=
    if i == 0 then ⟨0, .unit⟩
    else if i == 1 || i == 10 then ⟨i, .nat n⟩
    else if i == 2 then ⟨2, f (if raise then .raiseP else .modP n)⟩
    else if i == 3 then ⟨3, f (.effFn j n (if raise then 2 else 1))⟩
    else if i % 2 == 0 then ⟨i, f (if raise then .raiseP else .addP n)⟩
    else ⟨i, f (.effFn j n (if raise then 2 else 0))⟩
  return (o, r)

def randList {α : Type} (g : Rng → α × Rng) : Nat → Rng → List α × Rng
  | 0, r => ([], r)
  | n + 1, r =>
    let (x, r) := g r
    let (xs, r) := randList g n r
    (x :: xs, r)

/-- A random schedule: `preempt` with probability 1/4, else a random `pick`. -/
def randCs (r : Rng) (n : Nat) : List PChoice × Rng :=
  randList (fun r => let (x, r) := r.next 8; if x < 2 then (.preempt, r) else (.pick x, r)) n r

/-- One `acSeqSpec` sample: `none` if the hypothesis fails, else whether the conclusion holds. -/
def seqSample (v : Nat) (r : Rng) : Option Bool × Rng := Id.run do
  let (k, r) := r.next 2
  let (fac, r) := r.next 2
  let (init, r) := r.next 6
  let (n, r) := r.next 5
  let (ops, r) := randList randOp (n + 1) r
  let (cs, r) := randCs r 60
  match seqSpec init ops with
  | none => return (none, r)
  | some (t, fin) =>
    let s := runOn envB (seqProg k fac (.nat init) ops v) 3000 cs
    match s.halt with
    | none => return (some true, r)
    | some h => return (some (h == .done (.succeeded (.nat fin)) && outOf s == t), r)

/-- A random increment use. -/
def randInc (r : Rng) : IncUse × Rng := Id.run do
  let (x, r) := r.next 6
  let (i, r) := r.next 4
  let (j, r) := r.next 3
  let (md, r) := r.next 5
  if x == 0 then return (.reader j, r)
  else if x < 3 then return (.pure (2 + 2 * i) (md != 0), r)
  else return (.eff (3 + 2 * i) j (if md == 0 then 2 else if md == 1 then 3 else 0), r)

/-- Random acts that end every fiber `j < n`: a join or a cancel each (random order), cedes. -/
def randActs (n : Nat) (r : Rng) : List Act × Rng := Id.run do
  let mut acts : List Act := []
  let mut r := r
  for j in List.range n do
    let (c, r1) := r.next 4
    let (ce, r2) := r1.next 3
    r := r2
    acts := acts ++ List.replicate ce .cede ++ [if c == 0 then .cancel j else .join j]
  -- a join after a cancel too, sometimes
  let (x, r3) := r.next 3
  r := r3
  if x == 0 && n > 0 then acts := acts ++ [.join 0]
  return (acts, r)

/-- Reader order: every reader's values are non-decreasing between `init` and `fin`. -/
def monoOk (init fin : Nat) : List Val → Bool
  | [] => true
  | [.nat x] => init ≤ x && x ≤ fin
  | .nat x :: .nat y :: rest => init ≤ x && x ≤ y && monoOk init fin (.nat y :: rest)
  | _ => false

/-- One `acNoLostUpdate` sample: whether the conclusion holds. -/
def nluSample (v : Nat) (r : Rng) : Bool × Rng := Id.run do
  let (k, r) := r.next 2
  let (fac, r) := r.next 2
  let (init, r) := r.next 6
  let (n, r) := r.next 4
  let (us, r) := randList randInc (n + 1) r
  let (as, r) := randActs us.length r
  let (cs, r) := randCs r 80
  let s := runOn envB (prog k fac (.nat init) (us.map IncUse.toUse) as v) 6000 cs
  if !nluOk init us as s then return (false, r)
  match s.halt with
  | some (.done (.succeeded (.nat fin))) =>
    let readersOk := (us.zipIdx).all fun (x, j) =>
      match x with
      | .reader _ => monoOk init fin (readsOf (outOf s) j)
      | _ => true
    return (readersOk, r)
  | _ => return (true, r)

def gl : Nat := (AL.opNew 0 (.nat 0)).id

/-- A random use of statement 2 (user code `u0`). -/
def randUse (r : Rng) : Use × Rng := Id.run do
  let (x, r) := r.next 5
  let (i, r) := r.next 4
  if x < 3 then return (.counted (3 + 2 * i) (if x == 0 then 2 else gl), r)
  else if x == 3 then return (.reader i, r)
  else return (.op 0 .unit, r)

/-- One `acExclusive` sample: `highest ≤ 1`. -/
def exclSample (v : Nat) (r : Rng) : Bool × Rng := Id.run do
  let (k, r) := r.next 2
  let (n, r) := r.next 3
  let (us, r) := randList randUse (n + 2) r
  let (as, r) := randActs us.length r
  let (cs, r) := randCs r 80
  let s := runOn (envU u0) (prog k 0 (.nat 0) us as v) 3000 cs
  return (highest s ≤ 1, r)

/-- One twin sample (FIFO): the same halt and trace on both implementations. -/
def twinSample (r : Rng) : Bool × Rng := Id.run do
  let (n, r) := r.next 3
  let (us, r) := randList randUse (n + 1) r
  let (as, r) := randActs us.length r
  let a := runOn (envU u0) (prog 0 0 (.nat 1) us as) 3000 []
  let b := runOn (envU u0) (prog 1 0 (.nat 1) us as) 3000 []
  return (a.halt == b.halt && outOf a == outOf b, r)

def runMany {α : Type} (n : Nat) (seed : Nat) (g : Rng → α × Rng) : List α := Id.run do
  let mut r : Rng := ⟨seed⟩
  let mut out := []
  for _ in List.range n do
    let (x, r') := g r
    r := r'
    out := x :: out
  return out

def main (args : List String) : IO UInt32 := do
  let runs := (args.head? >>= String.toNat?).getD 300
  -- Phase 8 search: `acsmoke n b v0` uses the LCG seeds 1 + 10 b, 2 + 10 b, ... and skips the variants
  let b := (args[1]? >>= String.toNat?).getD 0
  let v0 := args[2]? == some "v0"
  let mut bad := false
  -- statement 1
  let s0 := runMany runs (1 + 10 * b) (seqSample 0)
  let inDom := (s0.filterMap id).length
  let fails := (s0.filter (· == some false)).length
  IO.println s!"acSeqSpec v0: {runs} samples, {inDom} in the domain, {fails} violations"
  if fails > 0 then bad := true
  -- statement 3
  let n0 := runMany runs (2 + 10 * b) (nluSample 0)
  let nf := (n0.filter (!·)).length
  IO.println s!"acNoLostUpdate v0: {runs} samples, {nf} violations"
  if nf > 0 then bad := true
  -- statement 2
  let e0 := runMany runs (3 + 10 * b) (exclSample 0)
  let ef := (e0.filter (!·)).length
  IO.println s!"acExclusive v0: {runs} samples, {ef} violations"
  if ef > 0 then bad := true
  (← IO.getStdout).flush
  if v0 then return (if bad then 1 else 0)
  let e100 := runMany runs 3 (exclSample 100)
  let eb := (e100.filter (!·)).length
  IO.println s!"acExclusive variant 100 (no lock): {eb} of {runs} samples break it"
  if eb == 0 then bad := true
  -- statement 4
  let t := runMany runs 4 twinSample
  IO.println s!"acTwin (FIFO, printed only): {(t.filter id).length} of {runs} samples equal"
  -- the battery variants on random scripts (statement 1) and on statement 3
  for i in List.range 13 do
    for w in List.range 4 do
      let v := vcode i w
      let ss := runMany (runs / 3) (10 + v) (seqSample v)
      let br := (ss.filter (· == some false)).length
      let ns := runMany (runs / 3) (20 + v) (nluSample v)
      let nb := (ns.filter (!·)).length
      IO.println s!"variant {v} (op {i}, kind {w}): acSeqSpec breaks {br}, acNoLostUpdate breaks {nb}"
  return (if bad then 1 else 0)

end AcSmoke

def main (args : List String) : IO UInt32 := AcSmoke.main args
