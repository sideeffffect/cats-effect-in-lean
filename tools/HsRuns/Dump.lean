import CatsEffectInLean.Proofs.Phase7.HotswapCommon

/-!
Dumper of the kernel runs of track H (decision 55, chunks). Not part of a library: run with
`lake env lean --run tools/HsRuns/Dump.lean <run name> <chunk>`. It prints `step <k>` lines for the
chunk boundaries (every `<chunk>` micro-steps, also inside a task: the root runs about 150
micro-steps without a task switch), each followed by
the `Repr` of the state, then `end <n>` with the number of micro-steps until the run stops, then the final `halt`, log
and instance table (`halt|...`, `log|...`, `insts|...`).
`tools/HsRuns/gen.py` writes the modules; its table `RUNS` and `inputOf` below use the same names.
-/

open CatsEffectInLean.Model CatsEffectInLean.Props.Phase7.Hotswap
open CatsEffectInLean.Proofs.Phase7.HotswapCommon

/-- `(kind, bs, fs, late, v)` of a run. -/
def inputOf : String → Nat × List IO × List (List Op) × List Op × Nat
  | "ref" => (0, P3, [], [.get 0, .swap 1], 0)
  | "twin" => (0, P3, [], [.get 0, .swap 1], 50)
  | "w4" => (0, P3, [[.swap 1, .get 0]], [.swap 2], 0)
  | "w6" => (2, P3, [[.swap 1, .get 0, .clear, .get 0]], [], 0)
  | "w5" => (0, P3, [[.swap 1], [.swap 2]], [], 0)
  | "w3" => (0, C3, [[.get 0], [.swap 1]], [], 0)
  | "v11" => (0, C3, [[.get 0], [.swap 1]], [], 11)
  | "v19" => (2, C3, [[.swap 0], [.get 0], [.swap 1]], [], 19)
  | n =>
    let v := (n.drop 1).toNat!
    if v ≤ 12 then (0, P3, [[.swap 1, .get 0]], [], v)
    else if v ≤ 16 then (2, P3, [[.swap 1, .clear]], [], v)
    else (2, P3, [[.get 0]], [], v)

def main (args : List String) : IO Unit := do
  match args with
  | [name, chunk] =>
    let (kind, bs, fs, late, v) := inputOf name
    let e := env P3 P3 bs u
    let mut s : Sched CounterMask := Sched.init counterMaskModel (prog kind fs [] late v)
    let mut n := 0
    let mut last := 0
    for _ in [0:900] do
      match s.halt with
      | some _ => break
      | none =>
        s := s.tickP {} counterMaskModel e (.pick 0); n := n + 1
        if s.halt.isNone && n - last ≥ chunk.toNat! then
          IO.println s!"step {n}"
          IO.println (Std.Format.pretty (repr s) 1000000)
          last := n
    IO.println s!"end {n}"
    IO.println ("halt|" ++ Std.Format.pretty (repr s.halt) 1000000)
    IO.println ("log|" ++ Std.Format.pretty (repr (logS s)) 1000000)
    IO.println ("insts|" ++ Std.Format.pretty (repr (instances (refsOf s))) 1000000)
  | _ => IO.eprintln "usage: Dump <run name> <chunk>"
