import CatsEffectInLean.Props.Phase6.Memoize

/-!
# `memosmoke`: random search of the `memoize` statements (Phase 8, track E)

The checks of `test/Phase6/MemoizeSmoke.lean` (same `fa` family, user code, schedule generator)
as an executable with a schedule count and a first seed, for larger searches:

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
    if x % 4 == 0 then cs := cs.push .preempt else cs := cs.push (.pick ((x / 4) % 3))
  return cs.toList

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

end MemoSmoke

open MemoSmoke in
def main (args : List String) : IO UInt32 := do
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
  out (if bad == 0 then "OK: no new violation" else s!"FOUND: {bad}")
  return (if bad == 0 then 0 else 1)
