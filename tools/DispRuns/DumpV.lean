import CatsEffectInLean.Proofs.Phase8.DispatcherValueCommon

/-!
Dumper of the kernel runs of the value harness (Phase 8 batch 8.13, track N8;
`Props/Phase8/DispatcherValue.lean`), as `Dump.lean` of track P7D (decision 55, chunks). Not part
of a library: run with `lake env lean --run tools/DispRuns/DumpV.lean <par> <aw> <input> <variant> <seed|-> <fuel> <chunk>`.
It prints `step <k>` lines for the chunk boundaries (between tasks, `cur = none`, about every
`<chunk>` micro-steps), each followed by the `Repr` of the state, then `end <n>` with the number
of micro-steps until the run stops (or `<fuel>`). `tools/DispRuns/gen.py --value` writes the modules.
-/

open CatsEffectInLean.Model CatsEffectInLean.Props.Phase7.Dispatcher
open CatsEffectInLean.Proofs.Phase7.DispatcherCommon
open CatsEffectInLean.Props.Phase8.DispatcherValue CatsEffectInLean.Proofs.Phase8.DispatcherValueCommon

def inputOf : String → Inp
  | "xv" => xv | "xv1" => xv1 | _ => xv

def main (args : List String) : IO Unit := do
  match args with
  | [par, aw, inp, v, seed, fuel, chunk] =>
    let x := inputOf inp
    let cs : List PChoice := if seed == "-" then [] else sched seed.toNat! 300
    let e := envV id x u
    let mut s : Sched CounterMask :=
      Sched.init counterMaskModel (prog (par == "true") (aw == "true") 1 .unit x.ws.length v.toNat!)
    let mut c := cs
    let mut n := 0
    let mut last := 0
    for _ in [0:fuel.toNat!] do
      match s.halt with
      | some _ => break
      | none =>
        s := s.tickP {} counterMaskModel e (c.headD (.pick 0)); c := c.tail; n := n + 1
        if s.cur.isNone && s.halt.isNone && n - last ≥ chunk.toNat! && n + 20 < fuel.toNat! then
          IO.println s!"step {n}"
          IO.println (toString (repr s))
          last := n
    IO.println s!"end {n}"
  | _ => IO.eprintln "usage: Dump <par> <aw> <input> <variant> <seed|-> <fuel> <chunk>"
