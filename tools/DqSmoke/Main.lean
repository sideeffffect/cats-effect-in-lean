import CatsEffectInLean.Proofs.Phase7.DequeueDefs

/-!
# `Dequeue`/`PQueue` smoke test (Phase 7, track D)

Random-schedule smoke test of the statements in `Props/Phase7/Dequeue.lean`. For each random
harness input (target, scripts, cancel plan) it checks the decidable hypotheses, then runs `runs`
random `PChoice` lists (preemption rate 0, 5, 20, 50 %, fuel 3000). Every run that stops must meet
the claim of each statement whose hypotheses hold: `seqSpec` (one fiber), `noDup`,
`noLossNoTakeN` (`noLoss` on scripts with `tryTake*N` is refuted, CE-0121: counted), `fifo` (dequeue, Queue methods, distinct elements), `noDeadlock` (mode cancelAll), `takerLiveness`
(producers and consumers, consumers joined). `atFront` (CE-0120) is checked only on the fixed
twin (variant 50); v3.7.1 is expected to fail it (counted, not an error).

`lake exe dqsmoke [cases] [runs] [seed]` (default 200 cases, 10 runs, seed 1). Exit code 1 if a
check fails. Test code, not part of the library.
-/

open CatsEffectInLean.Model
open CatsEffectInLean.Props.Phase7.Dequeue
open CatsEffectInLean.Proofs.Phase7.Dequeue
open CatsEffectInLean.Std.Dequeue (DOp vFixed)

namespace DqSmoke

def randChoices (g : StdGen) (n pp : Nat) : List PChoice × StdGen := Id.run do
  let mut g := g
  let mut cs : Array PChoice := #[]
  for _ in [0:n] do
    let (x, g1) := randNat g 0 99
    let (i, g2) := randNat g1 0 5
    g := g2
    cs := cs.push (if x < pp then .preempt else .pick i)
  return (cs.toList, g)

def pick (g : StdGen) (n : Nat) : Nat × StdGen := randNat g 0 (n - 1)

def randList (g : StdGen) : List Val × StdGen := Id.run do
  let (k, g) := pick g 4
  let mut g := g
  let mut l : Array Val := #[]
  for _ in [0:k] do
    let (x, g1) := pick g 10
    g := g1
    l := l.push (.nat x)
  return (l.toList, g)

/-- A random op: `pq` only the PQueue methods; `mode` 0 any, 1 producer, 2 consumer, 3 Queue methods. -/
def randOp (g : StdGen) (pq : Bool) (mode : Nat) : Op × StdGen :=
  let (i, g) := pick g 15
  let (x, g) := pick g 10
  let (fr, g) := pick g 2
  let (n, g) := pick g 3
  let (l, g) := randList g
  let fr := fr == 1 && !pq
  let a := Val.nat x
  let op : Op :=
    if mode == 1 then .op (.offer fr a)
    else if mode == 2 then .op (.take fr)
    else if mode == 3 then
      match i % 5 with
      | 0 => .op (.offer false a) | 1 => .op (.tryOffer false a) | 2 => .op (.take false)
      | 3 => .op (.tryTake false) | _ => .op .size
    else match i with
      | 0 => .op (.offer fr a) | 1 => .op (.tryOffer fr a) | 2 => .op (.take fr) | 3 => .op (.tryTake fr)
      | 4 => if pq then .op .size else .op .reverse
      | 5 => .op .size | 6 => .op (.tryOfferN fr l) | 7 => .op (.tryTakeN fr n) | 8 => .cede
      | 9 => .op (.offer fr a) | 10 => .op (.take fr) | 11 => .op (.tryOffer fr a)
      | 12 => .op (.tryTake fr) | 13 => .op (.tryOfferN fr l) | _ => .op (.tryTakeN fr n)
  (op, g)

def randScript (g : StdGen) (pq : Bool) (mode : Nat) : List Op × StdGen := Id.run do
  let (k, g) := pick g 4
  let mut g := g
  let mut s : Array Op := #[]
  for _ in [0:k + 1] do
    let (op, g1) := randOp g pq mode
    g := g1
    s := s.push op
  return (s.toList, g)

def randTgt (g : StdGen) (pq : Bool) : Tgt × StdGen :=
  let (c, g) := pick g 5
  (if c == 4 then (if pq then .pqU else .dqU) else (if pq then .pq c else .dq c), g)

/-- `tryOfferFrontN` with at most one element (the domain of `seqSpec`). -/
def seqOk (s : List Op) : Bool := s.all seqOpB

structure Stats where
  runs : Nat := 0
  stopped : Nat := 0
  fails : Nat := 0
  atFrontOld : Nat := 0
  lossTakeN : Nat := 0
  deriving Inhabited

def check (st : Stats) (name : String) (ok : Bool) (info : String) : IO Stats := do
  if ok then return st
  IO.println s!"FAIL {name}: {info}"
  return { st with fails := st.fails + 1 }

def main (args : List String) : IO UInt32 := do
  let cases := (args[0]? >>= String.toNat?).getD 200
  let runs := (args[1]? >>= String.toNat?).getD 10
  let seed := (args[2]? >>= String.toNat?).getD 1
  let mut g := mkStdGen seed
  let mut st : Stats := {}
  for c in [0:cases] do
    let (pqN, g1) := pick g 2; g := g1
    let pq := pqN == 1
    let (t, g2) := randTgt g pq; g := g2
    let (shape, g3) := pick g 4; g := g3
    -- shape 0: one fiber, any ops; 1: 2-3 fibers any ops; 2: producers/consumers; 3: Queue methods
    let (nf, g4) := pick g 2; g := g4
    let mut sc : Array (List Op) := #[]
    for j in [0:(if shape == 0 then 1 else nf + 2)] do
      let mode := if shape == 2 then (if j % 2 == 0 then 1 else 2) else if shape == 3 then 3 else 0
      let (s, g5) := randScript g pq mode; g := g5
      sc := sc.push s
    let scripts := sc.toList
    let (pc, g6) := pick g 3; g := g6
    let (pn, g7) := pick g 6; g := g7
    let (pi, g8) := pick g scripts.length; g := g8
    let plan : List (Nat × Nat) := if pc == 0 then [] else [(pn, pi)]
    for r in [0:runs] do
      let pp := [0, 5, 20, 50][r % 4]!
      let (cs, g9) := randChoices g 400 pp; g := g9
      st := { st with runs := st.runs + 3 }
      let info := s!"case {c} run {r} tgt {repr t} scripts {repr scripts} plan {plan}"
      -- cancelAll: noLoss, noDup, noDeadlock, fifo
      match runK le 0 t scripts plan .cancelAll cs with
      | some o =>
        st := { st with stopped := st.stopped + 1 }
        -- a canceled tryTake*N loses elements on v3.7.1 (CE-0121): counted, not an error;
        -- without tryTake*N the claim must hold (noLossNoTakeN)
        let takeN := scripts.any (·.any fun op => !notTakeNB op)
        if takeN then
          if lossB (some o) then st := { st with lossTakeN := st.lossTakeN + 1 }
        else
          st ← check st "noLossNoTakeN" (!lossB (some o)) info
        st ← check st "noDup" (!dupB scripts (some o)) info
        st ← check st "noDeadlock" (doneB o) info
        if !pq && shape == 3 && (allOffers scripts).Nodup then
          for ci in (List.range scripts.length).map some ++ [none] do
            for j in List.range scripts.length do
              st ← check st "fifo" (!fifoBadB scripts ci j (some o)) info
      | none => pure ()
      -- join: noDup, takerLiveness
      let consumerPlan := plan.all fun p => match scripts[p.2]? with | some s => consumerB s | none => true
      match runK le 0 t scripts plan (.join (takers scripts)) cs with
      | some o =>
        st := { st with stopped := st.stopped + 1 }
        st ← check st "noDup(join)" (!dupB scripts (some o)) info
        if shape == 2 && consumerPlan then
          st ← check st "takerLiveness" (liveOkB scripts plan o) info
      | none => pure ()
      -- one fiber: seqSpec
      if shape == 0 && seqOk scripts[0]! then
        let s := scripts[0]!
        match runK le 0 t [s] [] (.join [0]) cs with
        | some o =>
          st := { st with stopped := st.stopped + 1 }
          let spec := if pq then pqSpecRun le (capOf t) [] s else dqSpecRun (capOf t) [] s
          st ← check st "seqSpec" (events o.out == spec.1 && o.summary == specSummary spec.2) info
        | none => pure ()
    -- atFront on the fixed twin (and count v3.7.1 failures)
    if !pq then
      let (xs, g10) := randList g; g := g10
      let (l, g11) := randList g; g := g11
      if xs.length + l.length ≤ capOf t then
        let claim (o : Obs) : Bool :=
          doneB o && decide ((evOfferedN, 0, Val.pair (CatsEffectInLean.Model.Codec.listV l)
            (CatsEffectInLean.Model.Codec.listV [])) ∈ events o.out) &&
          ((drainedOf o.out).take l.length).isPerm l && (drainedOf o.out).drop l.length == xs
        let (cs, g12) := randChoices g 400 20; g := g12
        match runK le vFixed t [atFrontScript xs l] [] (.join [0]) cs with
        | some o => st ← check st "atFront(fixed)" (claim o) s!"xs {repr xs} l {repr l}"
        | none => pure ()
        match runK le 0 t [atFrontScript xs l] [] (.join [0]) cs with
        | some o => if !claim o then st := { st with atFrontOld := st.atFrontOld + 1 }
        | none => pure ()
  IO.println s!"dqsmoke: {cases} cases, {st.runs} runs, {st.stopped} stopped, {st.fails} failures; atFront fails on v3.7.1 in {st.atFrontOld} inputs (CE-0120); noLoss fails with tryTake*N in {st.lossTakeN} runs (CE-0121)"
  return (if st.fails == 0 then 0 else 1)

end DqSmoke

def main (args : List String) : IO UInt32 := DqSmoke.main args
