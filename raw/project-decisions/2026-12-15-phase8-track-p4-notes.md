# Phase 8 batch 8.5, track P4: review 24 N2 and N3, the multi-fiber schedule lemma (2026-12-15)

Source: own work of track P4 (decision 81). Do not edit.

## N2: Supervisor variant 13 (no `insertResult` gate)

- `Std/Supervisor.lean`, arm `kTok`, `rs = .none` branch: `sp.v == 13` gives `.flatMap (.start (ioOf src)) (SLam.monNone c.toVal).fn`. The child runs `fa` at once, also when `add` then rejects the call (`SV:304-311` without the gate). Only for `checkRestart = None`. The v3.7.1 mirror (variant 0) is unchanged.
- Schedule search (`#eval`): with schedule `[]` the late child never runs (`runsC 0 = 0`). `List.replicate n (.pick 0) ++ [.preempt, .pick 1]` gives `runsC 0 = 1` on v13 first at `n = 37`. On v0 no `n` gave `runsC 0 = 1`.
- Kernel (`Proofs/Phase7/SupervisorWitness.lean`): `closedNoRun_v13 : ¬ supClosedNoRunV 13` (late call 0, schedule `csV13`, fuel 800: `rejectedC 0 = 1`, `runsC 0 = 1`, contradiction with part 1). `closedNoRun_v13_sched_v0`: the same schedule on v0 gives `rejectedC 0 = 1`, `runsC 0 = 0`.
- `lake build CatsEffectInLean.Proofs.Phase7.SupervisorWitness`: 371 s (was 4:50). Module already in `HeavyProofs` and `heavyModules`.

## N3: `std.Queue.twinSeq` registry note

- `SameResults a b s` is `∀ o ∈ runs a …, ∃ o' ∈ runs b …` (same summary and trace). `runs` is `outcomesP` (`∃ fuel cs`). So `seqSpec` of both sides is not enough: side `b` also needs a halting run for every script (a progress lemma).
- Two more gaps: `seqSpec` fixes `events o.out`, `SameResults` compares `o.out` itself; `ruleOf` gives `block intMax` to `unboundedForConcurrent` and `.unbounded` to `unbounded`.
- Finding for the reviewer: for the unbounded pair, a script with intMax (2^31 - 1) offers or more blocks on the Concurrent side in the model and not on the Async side. A refutation needs the progress lemma; a Scala reproducer needs about 2^31 elements (not feasible in memory). Not recorded as a bug.

## The schedule lemma for any number of fibers (`Proofs/Phase8/MultiFiber.lean`)

- `Spec cfg mm env Q io`: two predicates (`run x t`: good running state; `idle fs h`: good world between tasks) and six obligations: `init` (the world of `Sched.init`), `step` (one iteration for all counters gives `GoodRes`: a good running state with `pendingCancel = false` and no broken invariant, or a good world after the task ends; never `fatal`/`uncaught`/`aborted`), `preempt` (not at `EndFiber`), `resume` (root without outcome: each ready task `i` is a fiber task `j` whose `resume` with `ready.eraseIdx i` is good), `done` (root outcome `oc` gives `Q (obsOf (.done oc) h)`), `blocked` (root without outcome, ready list empty: no timers and `Q (obsOf .blocked h)`).
- `outcomes_of_spec : ∀ o, outcomesP cfg mm env io o → Q o`; `halts_of_spec` (halt form). Axioms: `propext`, `Quot.sound`.
- The `timers` obligation is needed only at the blocked halt (in `Sched.tick` the done check comes first). A first version had separate `timers` and `broken` obligations for every good world; `broken` was not used, `timers` moved into `blocked`. Then the single-fiber end states (`TermS` with an outcome says nothing about timers) fit.
- Non-vacuity: `sfSpec` builds a `Spec` from the hypotheses of `SingleFiber.outcomes_of_good` (`run` = a state of a good family; `idle` = start, auto-yield, cede, end). `outcomes_of_good_via_spec` gives the single-fiber lemma from `outcomes_of_spec`. So every proven single-fiber `seqSpec` also follows from the new lemma.
- Toolkit: `MStep` (= `SingleFiber.Step` without `chkRun`), `MCStep`, `goodRes_of_mStep`, `goodRes_of_mCStep`, `mStep_of_step`.
- Build: `lake build …MultiFiber` 1.7 s, 0.8 GB. Not heavy.

## What a queue `seqSpec` proof still needs

- A `Spec` instance for the start-then-join harness. Trace (bounded 2, `[offer 1, take]`, FIFO): root steps 1-4 start the child; root steps 5-13 run the join protocol (`IO.joinOf`: `ioCont` cell, `uncancelable`, `joinReg` registers `(h, .join s)` in the child callbacks or reads the outcome, `onCancel(unmask(contGet s))`, `contGet` on `initial` suspends). The child runs its script. Its `done` runs the callback: cont `initial` → result; `waiting` → wakes the root (`asyncContinueSuccessfulR`, `objectState .val`, enqueue). The root resumes and unwinds.
- Tiny two-fiber program (child `pure 7`, root `start` then `IO.joinOf`): BFS over `tickP` choices: 247 reachable normalized states, every halt is `done (succeeded (ocSucceeded (nat 7)))`. Interleavings: the child can end before `joinReg` (Right oc path), between `joinReg` and `contGet` (cont result, `contGet` returns at once), or after the suspension (wake).
- Shared heap fields: `conts`, `handles`, `trace`, `ready`. The child's blocking queue paths allocate conts (`ioCont`, `deferredReg` with `freshHandle`). The `idle` predicate needs a frame: the child families must be parametric in the conts and handles that the root allocated, and the root's join states must be parametric in the child's state.
- `sym_run` is tied to `RunF`/`Step` (one fiber). Two-fiber families need `MStep` support in the tactic, or a product construction that runs `sym_run` on each side separately and proves a commutation lemma for steps of the two fibers that touch disjoint heap fields.
- Estimate: more than one batch (the product predicates, the frame, the tactic change, then the four state invariants).
