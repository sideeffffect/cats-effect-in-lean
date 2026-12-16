import CatsEffectInLean.Proofs.Phase7.HotswapCommon
import CatsEffectInLean.Proofs.Phase8.HotswapSwapOwnFixedCommon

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
  -- track N9 (`std.Hotswap.swapReturnsOwn`, CE-0149)
  | "own_ref" => (2, P3, [[.swap 1], [.swap 2]], [], 0)
  | "own_w" => (2, P3, [[.swap 1], [.swap 2]], [], 0)
  | "own_v7" => (2, P3, [[.swap 1], [.swap 2]], [], 7)
  | "own_clr" => (2, P3, [[.swap 1], [.clear]], [], 0)
  -- track N10 (review 34 N3): the fixed twin (variant 51) on the CE-0149 inputs
  | "fix_ref" => (2, P3, [[.swap 1], [.swap 2]], [], 51)
  | "fix_clr" => (2, P3, [[.swap 1], [.clear]], [], 51)
  | n =>
    let v := (n.drop 1).toNat!
    if v ≤ 12 then (0, P3, [[.swap 1, .get 0]], [], v)
    else if v ≤ 16 then (2, P3, [[.swap 1, .clear]], [], v)
    else (2, P3, [[.get 0]], [], v)

/-- Track N9: the run takes the choice `preempt` at micro-step `k` (0-based), `pick 0` elsewhere
(the schedule `List.replicate k (.pick 0) ++ [.preempt]`). Chunk boundaries at `k` and `k + 1`. -/
def preOf : String → Option Nat
  | "own_ref" => some 109
  | "own_clr" => some 109
  | "fix_ref" => some 109
  | "fix_clr" => some 109
  | _ => none

def main (args : List String) : IO Unit := do
  match args with
  | [name, chunk] =>
    let (kind, bs, fs, late, v) := inputOf name
    -- track N10: the runs `fix_*` use the environment of the fixed twin
    let e := if name.startsWith "fix_" then
      CatsEffectInLean.Proofs.Phase8.HotswapSwapOwnFixedCommon.fenv else env P3 P3 bs u
    let mut s : Sched CounterMask := Sched.init counterMaskModel (prog kind fs [] late v)
    let mut n := 0
    let mut last := 0
    for _ in [0:900] do
      match s.halt with
      | some _ => break
      | none =>
        let c : PChoice := if preOf name == some n then .preempt else .pick 0
        s := s.tickP {} counterMaskModel e c; n := n + 1
        let force := match preOf name with
          | some k => n == k || n == k + 1
          | none => false
        if s.halt.isNone && (force || n - last ≥ chunk.toNat!) then
          IO.println s!"step {n}"
          IO.println (Std.Format.pretty (repr s) 1000000)
          last := n
    IO.println s!"end {n}"
    IO.println ("halt|" ++ Std.Format.pretty (repr s.halt) 1000000)
    IO.println ("log|" ++ Std.Format.pretty (repr (logS s)) 1000000)
    IO.println ("insts|" ++ Std.Format.pretty (repr (instances (refsOf s))) 1000000)
  | _ => IO.eprintln "usage: Dump <run name> <chunk>"
