import CatsEffectInLean.Proofs.Phase8.HotswapSwapOwnFixedCommon

/-!
Track N10 (review 34 N3): schedule search of the CE-0149 inputs, v3.7.1 (variant 0) against the
fixed twin (variant 51). For each `k` in `0..<maxK`: the schedule `pick 0` × k, `preempt`, FIFO
(`HotswapSwapOwnCommon.schOf (some k)`), fuel 900. Prints, per input and variant, the number of
runs that stop `Succeeded(())` with each swap result `Right(i)` and instance `i` of the swap's own
resource ("ok"), and the list of `k` that break it. Not a lake module. Track N10 ran it
compiled through a temporary `lean_exe` (srcDir spikes/n10-probe, root HsFixSched; about 1 s per
run); `lake env lean --run spikes/n10-probe/HsFixSched.lean <maxK>` also works, slower.
-/

open CatsEffectInLean.Model CatsEffectInLean.Props.Phase7.Hotswap
open CatsEffectInLean.Proofs.Phase7.HotswapCommon
open CatsEffectInLean.Proofs.Phase8.HotswapSwapOwnCommon
open CatsEffectInLean.Proofs.Phase8.HotswapSwapOwnFixedCommon

/-- The conclusion of `hsSwapOwnV` on one stopped run. -/
def okRun (fs : List (List Op)) (s : Sched CounterMask) : Bool :=
  s.halt == some (.done (.succeeded .unit)) &&
  (List.range fs.length).all fun t =>
    let ops := runOpsOf 2 (fs.getD t [])
    (List.range ops.length).all fun n =>
      match ops[n]? with
      | some (.swap j) =>
        match (resultsOf t (logS s))[n]? with
        | some (.right (.nat i)) =>
          match (instances (refsOf s))[i]? with
          | some (.pair (.nat j') _) => j' == j
          | _ => false
        | _ => false
      | _ => true

def main (args : List String) : IO Unit := do
  let maxK := (args.headD "400").toNat!
  let inputs : List (String × List (List Op)) :=
    [("swap/swap", [[.swap 1], [.swap 2]]), ("swap/clear", [[.swap 1], [.clear]])]
  for (nm, fs) in inputs do
    for v in [0, 51] do
      let mut ok := 0
      let mut bad : Array Nat := #[]
      let mut unstopped := 0
      for k in List.range maxK do
        let s := if v == 0 then runOwn 2 fs (some k) 0 else runFix 2 fs (some k)
        if s.halt.isNone then unstopped := unstopped + 1
        else if okRun fs s then ok := ok + 1
        else bad := bad.push k
      IO.println s!"{nm} variant {v}: k in 0..{maxK - 1}: ok {ok}, not stopped {unstopped}, broken {bad.size}: {bad.toList}"
