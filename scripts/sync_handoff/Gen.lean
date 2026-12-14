/-
Printer for the Phase 8 track P proof of `std.Queue.Synchronous.tryHandoff` (not part of the build).
It runs the model with schedule `[]` and prints each state `A<k>` / `B<k>` with the element `x`
free: the marker `Val.nat 987654321` becomes `x`, and every closure id (≥ 10^6, decodable) becomes
`2 * valToNat (V) + 1` (lib) or `2 * valToNat (V)` (user). The kernel then compares ids structurally;
a huge id literal next to a free variable makes the kernel give up GMP arithmetic and explode.
Usage: `SYNC_HANDOFF_OUT=<dir> lake env lean scripts/sync_handoff/Gen.lean`, then
`python3 scripts/sync_handoff/build.py <dir> .`.
-/
import CatsEffectInLean.Props.Phase7.Queue
open CatsEffectInLean.Model CatsEffectInLean.Model.Codec CatsEffectInLean.Props.Phase7.Queue

def pMark : Val := .nat 987654321

partial def hasP : Val → Bool
  | .nat 987654321 => true
  | .pair a b => hasP a || hasP b
  | .left v | .right v | .some v | .ocSucceeded v => hasP v
  | .fn id => idHasP id
  | _ => false
where idHasP (id : Nat) : Bool :=
  if id < 1000000 then false else
  match cloOfId id with
  | some c => hasP c
  | none => false

/-- Replace marker and symbolic ids in a repr text. -/
partial def subst (s : String) : String := Id.run do
  let s := s.replace "CatsEffectInLean.Model.Val.nat 987654321" "x"
  -- scan digit runs
  let cs := s.toList
  let mut out : String := ""
  let mut i := 0
  let arr := cs.toArray
  while i < arr.size do
    let c := arr[i]!
    if c.isDigit && (i == 0 || !(arr[i-1]!.isAlphanum || arr[i-1]! == '_' || arr[i-1]! == '.')) then
      let mut j := i
      while j < arr.size && arr[j]!.isDigit do j := j + 1
      let tok := String.ofList (arr.extract i j).toList
      let n := tok.toNat!
      if n ≥ 1000000 && (cloOfId n).isSome then
        match cloOfId n with
        | some cv =>
          let inner := subst ((repr cv).pretty 100000000)
          if n % 2 == 1 then out := out ++ s!"(2 * valToNat ({inner}) + 1)"
          else out := out ++ s!"(2 * valToNat ({inner}))"
        | none => out := out ++ tok
      else out := out ++ tok
      i := j
    else
      out := out.push c
      i := i + 1
  return out

def states (io : IO) (n : Nat) : List (Sched CounterMask) :=
  (List.range (n+1)).map fun k => runSchedStateP {} counterMaskModel henv k [] (Sched.init counterMaskModel io)

def gen (io : IO) (n : Nat) (pre : String) : String :=
  let ss := states io n
  String.intercalate "\n\n" ((ss.zipIdx).map fun (s, k) =>
    s!"def {pre}{k} (x : Val) : Sched CounterMask :=\n  " ++ subst ((repr s).pretty 100000000))

def outDir : IO String := return (← IO.getEnv "SYNC_HANDOFF_OUT").getD "."

#eval do IO.FS.writeFile s!"{← outDir}/statesA.txt" (gen (handoffRoot pMark) 65 "A")
#eval do IO.FS.writeFile s!"{← outDir}/statesB.txt" (gen (handoffOfferRoot pMark) 75 "B")
