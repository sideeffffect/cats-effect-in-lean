# Phase 8 batch 8.4 track P3: proof notes (2026-12-14/15)

Source: own findings of the track P3 agent.

## Result

- `std.AtomicCell.seqSpec` proven: `CatsEffectInLean.Proofs.Phase8.ACSeq.acSeqSpec_proven : Props.Phase7.AtomicCell.acSeqSpec`. Axioms: propext, Classical.choice, Quot.sound.
- Modules: `ACEnv`, `SymRunAC`, `ACSeqDefs`, `ACSeqStep` (default target, through Registry); `ACSeqK0` (20:44 min, 2.0 GB), `ACSeqK1` (20:18 min, 2.0 GB), `ACSeqSpec` (1 s) in HeavyProofs (decision 69). The registry entry moved to RegistryHeavy.
- Open with notes: `std.Queue.Concurrent.seqSpec`, `std.Queue.Async.seqSpec`, `std.Queue.twinSeq`, `std.Dequeue.seqSpec`, `std.PQueue.seqSpec`.

## Ranking (feasibility)

1. AtomicCell.seqSpec: the only one-fiber harness (`seqProg` runs the script in the root fiber). Needs cede steps and user functions with free ids.
2. Queue Concurrent/Async seqSpec, twinSeq, Dequeue, PQueue: the harness is `runs k [s] [] (.join [0])`: the root starts a child that runs the script, then joins it. Two live fibers; the single-fiber lemma does not apply. Missing: a two-fiber start-then-join schedule lemma. Then per family: ScalaQueue state invariant (Concurrent), ring-buffer invariant with index arithmetic modulo cap (Async), BankersQueue rebalance lemma (Dequeue), binomial-heap minimum for an order total only on the offered elements (PQueue). twinSeq: both sides' seqSpec or a simulation.

## New generic lemmas and tactic changes

- `SingleFiberDefs.CStep`, `RunF.cede`: a cede of the only fiber; resume with CedeR = `succeededK cfg mm env s.1 () 0`.
- `SingleFiber`: `Inv.cready` (the state after the yield of a cede), `inv_cready_tick`, `step_of_CStep`, `halt_of_inv`, `halts_of_good` (halt form: `(runSchedStateP …).halt = some h → Q (obsOf h liveHeap)`), `RunF.trans`, `RunF1.trans_runF`, `RunF1.runF`. `Inv.halted` now carries Q for the halt.
- `SymRun`: `Profile` (dispatch family, step function, lemma names), optional user-id rule (`goUserP`, `hUser`), free ids rewritten by equation hypotheses of the goal, cede steps (`CStep` proof by `symNorm` of `succeededK`), `stopCede` (metavariable target stops at `.flatMap .cede k`), `natNorm` handles closed `Nat.zero`/`Nat.succ`.
- `ACEnv`: decoder copies of `AtomicCell.dispatch.go behavedU` with equality proofs `go_succP`, `go_libP`, `go_userP` (proven by `simp only […]; rfl`), `envB_eq`.

## Proof structure

- Boundary `bnd k a rest ds out`: `seqIO (cellK k) rest`, refs `[emptyCell, .nat a]` (k = 0) or `[.nat a, emptyCell]` (k = 1), Deferred table `ds`, trace `out`.
- Segments per k (23): initOf, initEmpty, endSeg, get, set, getAndSet, modify(+n), update/getAndUpdate/updateAndGet(+n), raise for 2/4/6/8, eval* (3 ok md 1; 3/5/7/9 err md 2; 5/7/9 ok md 0). Every op with a lock adds one DeferredCell. Effects trace marker then answer.
- An effect with j cedes: `cases j`; zero: direct run; succ: run to the cede loop (`sym_run_ac_cede`, metavariable target), then `cfLoop ⟨_, …, _⟩` (the elaborator unifies the 17 LoopCtx fields with the reached state), then the end of the behaviour.
- `ACSeqStep.stepSeg`: case analysis of `stepSpec` (split on the match and the ifs); `notLib_of_ofId` gives `¬ isLibId f`.

## Gotchas

- `j + 1` inside a value: kernel whnf gives `Nat.add._f 0 PUnit.unit j`; the match of `BH.call` on `.effStep (j+1)` is then stuck. State `cfStep` with `Nat.succ j`; after `cases j` rewrite `hf` with `Nat.add_one`.
- A user call with a free id `f`: give `hf : BH.ofId? f = some h` and `¬ (isLibId f = true)` as hypotheses (the second decides the lib/user test).
- `omit cfg mm env in` fails for a theorem that uses the section variables through `RunF cfg mm env`.

## Real-library check

`spikes/atomiccell-seq/AtomicCellSeqCheck.scala`: k in 0..1 (ConcurrentImpl via the private[effect] `AtomicCell.concurrent`, as difftest Interp), fac in 0..1, init in {0, 5}, scripts of length <= 3 over 15 ops and <= 2 over 25 ops: 32288 runs. v3.7.1 and 3.7.1-89-de84c01: FIFO 32288/32288, TestControl 2 seeds 64576/64576, default runtime 32288/32288, `CHECK OK acSeqSpec`.

## Not done

- N1-style corollary (every script has an observation): needs a progress lemma (the chain reaches a halt for enough fuel); not cheap.
- Kernel wrong-function row for Mutex statement 10 (review batch 23 N2): the Mutex model has no variant parameter; a reentrant variant needs a model change. Not cheap; left for a later track.
