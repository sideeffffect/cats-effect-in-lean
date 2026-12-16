import CatsEffectInLean.Proofs.Phase7.HotswapCommon

/-! Track N9 spike (compiled through a temporary `lean_exe`): search a schedule
`pick 0 ^ k ++ [preempt]` (then FIFO) where a `Hotswap#swap` of one fiber returns the instance of
the other fiber's swap (kind 2 = `Hotswap.create`), or raises. Args: kind, `swap`|`clear`, max k. -/

open CatsEffectInLean.Model CatsEffectInLean.Props.Phase7.Hotswap
open CatsEffectInLean.Proofs.Phase7.HotswapCommon

def main (args : List String) : IO Unit := do
  let kind := (args.getD 0 "2").toNat!
  let fs : List (List Op) := if args.getD 1 "swap" == "clear" then [[.swap 1], [.clear]] else [[.swap 1], [.swap 2]]
  let maxK := (args.getD 2 "400").toNat!
  let e := env P3 P3 P3 u
  let mut s : Sched CounterMask := Sched.init counterMaskModel (prog kind fs [] [] 0)
  let mut prev := ""
  for k in [0:maxK] do
    if s.halt.isSome then break
    let t := runSchedStateP {} counterMaskModel e 2000 [.preempt] s
    let lg := logS t
    let line := s!"halt={repr t.halt} r0={repr (resultsOf 0 lg)} r1={repr (resultsOf 1 lg)} insts={repr (instances (refsOf t))}"
    if line != prev then
      IO.println s!"k={k} {line}"
      prev := line
    s := s.tickP {} counterMaskModel e (.pick 0)
