import Std.Data.HashSet
import CatsEffectInLean.Props.Phase6.Memoize

/-!
# `memosmoke`: random search of the `memoize` statements (Phase 8, track E)

The checks of `test/Phase6/MemoizeSmoke.lean` (same `fa` family, user code, schedule generator)
as an executable with a schedule count and a first seed, for larger searches, and the
wrong-function test of that file (`get := fa`, no cache) on the same random schedules:

    lake exe memosmoke [schedules] [base] [len]

Original header:

# Smoke tests of the `memoize` properties (track M, Phase 6)

Random `PChoice` schedules (a fixed LCG; preemption with probability 1/4 at each micro-step) on
a family of `fa`, for the three statements of `Props/Phase6/Memoize.lean`, and wrong-function
tests. Native evaluation (`#guard`), not part of the build:

    lake env lean test/Phase6/MemoizeSmoke.lean

Results are in `wiki/cats-effect/memoize-model.md`.
-/

open CatsEffectInLean.Model
open CatsEffectInLean.Model.Codec
open CatsEffectInLean.Props.Phase6.Memoize

namespace MemoSmoke

/-- User code of the `fa` family (even ids, `id / 2`): 1 `_ => pure 7`, 2 `_ => canceled`,
3 the thunk `IO.ref(0)` (a new cell each time: the value tells evaluations apart). -/
def uR (id : Nat) (_ : Val) (v : View) : UserResult :=
  match id / 2 with
  | 1 => { out := .prog (.pure (.nat 7)) }
  | 2 => { out := .prog .canceled }
  | 3 => { effects := [.allocRef (.nat 0)], out := .ret (.ref v.refs.length) }
  | _ => { out := .throw { code := 0 } }

def u : UserEnv := { call := fun id a refs => uR id a { refs }, callV := uR }

/-- The `fa` family. -/
def fas : List (String × IO) :=
  [("pure", .pure (.nat 7)), ("error", .error { code := 5 }), ("canceled", .canceled),
   ("cede-pure", .flatMap .cede (.user 2)), ("sleep-pure", .flatMap (.sleep 10) (.user 2)),
   ("cede-canceled", .flatMap .cede (.user 4)), ("unc-canceled", .uncancelable (.user 4)),
   ("newRef", .delay (.user 6)), ("never", Timeout.neverIO)]

/-- A random schedule: `len` choices, `preempt` with probability 1/4, else `pick` of a random index. -/
def sched (seed len : Nat) : List PChoice := Id.run do
  let mut x := seed * 2654435761 + 12345
  let mut cs : Array PChoice := #[]
  for _ in [0:len] do
    x := (x * 1103515245 + 12345) % 2147483648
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

def fuel : Nat := 3000

-- seeds `b, ..., b+n-1`, schedule length `len`
variable (b n len : Nat)

def runs (variant : Nat) (counted : Bool) (fa : IO) : List (Sched CounterMask) :=
  (List.range' b n).map fun i =>
    run fa u fuel (sched i len) (if counted then countedTwoGets variant else twoGets variant)

def stuck (s : Sched CounterMask) : Bool := s.halt == some .blocked && memoFinished s 0
def agreeOK (s : Sched CounterMask) : Bool :=
  match s.halt with
  | some (.done (.succeeded (.pair oa ob))) => oa == ob
  | _ => true
def done (s : Sched CounterMask) : Bool := match s.halt with | some (.done _) => true | _ => false

/-! ## Wrong-function tests

Ported from `test/Phase6/MemoizeSmoke.lean` (review batch 21, C4). A `memoize` whose `get` is `fa` itself (no cache). The test programs below have the shape of
`twoGets` and `countedTwoGets` with `get := fa` (user closures, namespace 33, test only). -/

def wns : Nat := 33

/-- `fa.start.flatMap(a => fa.start.flatMap(b => a.join.flatMap(oa => b.join.map(ob => (oa, ob)))))`
and the counted form `Ref(0).flatMap(c => (incr c *> fa) >> (incr c *> fa))`. -/
inductive WLam where
  | afterA | afterB (a : Nat) | thenJoin (b : Nat) | pairWith (oa : Val) | counted | second (c : Nat)

def WLam.toVal : WLam → Val
  | .afterA => cloVal wns 0 []
  | .afterB a => cloVal wns 1 [.fiber a]
  | .thenJoin b => cloVal wns 2 [.fiber b]
  | .pairWith oa => cloVal wns 3 [oa]
  | .counted => cloVal wns 4 []
  | .second c => cloVal wns 5 [.ref c]

def WLam.fn (l : WLam) : Fn := userFn l.toVal

def wu (fa : IO) : UserEnv :=
  let callV : Nat → Val → View → UserResult := fun id a v =>
    match (cloOfId id).bind ofCloVal with
    | some (33, 0, []) => match a with
      | .fiber x => { out := .prog (.flatMap (.start fa) (WLam.afterB x).fn) }
      | _ => { out := .throw { code := 0 } }
    | some (33, 1, [.fiber x]) => match a with
      | .fiber y => { out := .prog (.flatMap (IO.joinOf x (v.outcome x)) (WLam.thenJoin y).fn) }
      | _ => { out := .throw { code := 0 } }
    | some (33, 2, [.fiber y]) => { out := .prog (.map (IO.joinOf y (v.outcome y)) (WLam.pairWith a).fn) }
    | some (33, 3, [oa]) => { out := .ret (.pair oa a) }
    | some (33, 4, []) => match a with
      | .ref c => { out := .prog (.flatMap (srcIO fa (.ref c)) (WLam.second c).fn) }
      | _ => { out := .throw { code := 0 } }
    | some (33, 5, [.ref c]) => { out := .prog (srcIO fa (.ref c)) }
    | _ => uR id a v
  { call := fun id a refs => callV id a { refs }, callV }

def wrongTwo (fa : IO) : IO := .flatMap (.start fa) WLam.afterA.fn
def wrongCounted : IO := .flatMap (.delay TLam.newCounter.fn) WLam.counted.fn

def wrun (fa : IO) (cs : List PChoice) (io : IO) : Sched CounterMask :=
  runSchedStateP {} counterMaskModel (env fa (wu fa)) fuel cs (Sched.init counterMaskModel io)

/-- The wrong-function runs on the same random schedules. -/
def wruns (counted : Bool) (fa : IO) : List (Sched CounterMask) :=
  (List.range' b n).map fun i =>
    wrun fa (sched i len) (if counted then wrongCounted else wrongTwo fa)

end MemoSmoke

open MemoSmoke in
def main (args : List String) : IO UInt32 := do
  let (pats, noPre) := schedCheck 5000
  IO.println s!"sched check (review batch 22, C3): {pats} distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); {noPre} seeds with no preemption in them"
  if pats < 500 || noPre == 0 then
    IO.println "FOUND: weak schedule draw"
    return 3
  let n := (args.getD 0 "100").toNat!
  let b := (args.getD 1 "0").toNat!
  let len := (args.getD 2 "150").toNat!
  let out (m : String) : IO Unit := do IO.println m; (← IO.getStdout).flush
  out s!"memosmoke schedules {n} base {b} len {len}"
  let mut bad := 0
  for (nm, fa) in fas do
    let rs := runs b n len 0 false fa
    let st := (rs.filter stuck).length
    let dn := (rs.filter done).length
    let ag := (rs.filter (!agreeOK ·)).length
    let mx := ((runs b n len 0 true fa).map counter).foldl max 0
    let st1 := ((runs b n len 1 false fa).filter stuck).length
    out s!"{nm}: done {dn} stuck(v0) {st} stuck(fixed twin) {st1} getsAgree viol {ag} maxCounter {mx}"
    -- stuck on v0 is the known CE-0030 family (self-canceling fa); the rest must be 0
    let knownStuck := ["canceled", "cede-canceled", "unc-canceled"].contains nm
    bad := bad + ag + st1 + (if mx > 1 then 1 else 0) + (if knownStuck then 0 else st)
  -- sensitivity (review batch 21, C4): the wrong function `get := fa` (no cache) must break
  -- `getsAgree` (`fa = IO.ref(0)`: two evaluations give two cells) and `atMostOnce` (counter 2)
  let mut wAg := 0
  let mut wMx := 0
  for (nm, fa) in fas do
    let ag := ((wruns b n len false fa).filter (!agreeOK ·)).length
    let mx := ((wruns b n len true fa).map counter).foldl max 0
    out s!"wrong function {nm}: getsAgree viol {ag} maxCounter {mx}"
    wAg := wAg + ag
    wMx := max wMx mx
  out s!"wrong function (get := fa): getsAgree viol {wAg}, maxCounter {wMx}"
  let sens := wAg > 0 && wMx > 1
  unless sens do out "SENSITIVITY FAILED: the wrong function was not detected"
  out (if bad == 0 then "OK: no new violation" else s!"FOUND: {bad}")
  unless sens do return 2
  return (if bad == 0 then 0 else 1)
