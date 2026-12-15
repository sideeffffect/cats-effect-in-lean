# Phase 8 batch 8.9, track Q4: family chains for the Queue harness (2026-12-15)

Source: own work of the track Q4 agent. Branch `feat/queue-concurrent-seqspec-proof-1`, from `9e3c034`.

## Goal

Prove `std.Queue.Concurrent.seqSpec` (`Props.Phase7.Queue.concSeqSpec`), then the Async row if it follows.

## Result

Not proven. Both rows stay open. The frame problem of track Q3 is solved for the child ops and for the root join protocol. The coupling invariant and the `MultiFiber.Spec` instance are not written.

## Findings

1. `ConcAny` needs `1 ≤ cap` for `boundedConc` (`ConcKeep`). So the `boundedConc 0` root path (review batch 28, N5) is outside the row. No case is needed.
2. Frame problem. Both fibers append to `conts` (`ioCont`, index `conts.length`) and increment `handles` (`deferredReg`, `joinReg`). A segment stated with `h.conts ++ [cell]` does not hold after a preemption, because the other fiber can append in between.
3. Solution: family chains (`FChain`, `Proofs/Phase8/FamChain.lean`). Every middle state is a function of a frame. The child frame `CFr` holds the resume tag, the callbacks of the child entry, the fiber table and the heap. The child owns the heap fields `refs`, `out`, `deferreds` (`ownC`). The root frame `RFr` holds the resume tag, both table entries and the heap. A family is transparent (`TrC`, `TrR`) when the family at a changed frame is the old state with the changed shared fields. Then a state after a preemption is the same family at a new frame, so it is again on the chain.
4. Transparency is proven by definitional unfolding (`isDefEq` on the closed statement). The first family that is not transparent is the state after an allocation: it stores `conts.length` or `handles`. The chain is cut there. The next part takes the index as a free parameter (`c`, `hd`) and the precondition `H.conts[c]? = some cell` (the `contGet` step reads it).
5. Cut positions: `take` on empty, after 12 steps (`ioCont`) and 2 more steps (`deferredReg`); `offer` on a full bounded queue, after 13 steps and 2 more steps; root join, after 2 steps from `jp1` (cell) and 3 steps from `jp3` (`joinReg`: handle and the join callback on the child entry).
6. `joinReg` writes `{ c with outcome := none, callbacks := ... }`. With a free child entry `w.c` and the precondition `w.c.outcome = none`, the target frame must also set `outcome := none` (`regR`), else the symbolic state and the target differ in one field.

## Tactic notes (`FamSymRun.lean`)

- `fsym_run n`: one symbolic run for all frames (fields of the frame structure as free variables), then each state is abstracted to a family `fun w => st[fields := w.j]`, then `Tr` is proven for each family in run order. The error names the first family that is not transparent ("family i (after i steps)"). That is the cut position.
- `fsym_state S k` closes a definition `W → LState` with the `k`-th state, or the first state at `IO.endFiber`. `fsym_state_c S k c` and `fsym_state_h S k hd` generalize `conts ++ [x]`/`conts.length` and `handles + 1`/`handles`. `fsym_state_pre S k P` adds the facts of the precondition `P w`.
- The goal can use an `abbrev` of `FChain` (the tactic unfolds reducible definitions of the goal).
- A precondition behind a definition (`HasCell c`) is unfolded by `whnf`.
- Gotcha: `obtain ⟨ho, hf⟩ := hq` after a target metavariable `?T` was created makes `?T` a delayed metavariable; the tactic then needs the head metavariable. Do `obtain` before the `have ... ?T`.
- Gotcha: a definition built by a tactic must not destructure its hypothesis (`obtain` in the body): the value is then `And.casesOn hq ...`, which does not reduce for a free `hq`. The decoder hypotheses are split by the tactic context anyway.
- Cost: `QueueFam.lean` (17 chains) checks in about 60 s.

## Remaining gap (precise)

1. Frame forms for the other segments: Synchronous ops, `cede`, child start and end (`child_end_*`), root done-during-join paths (`jp*_done`, `jp*_res`), drain loop, root start (frames `PFr`, `AFr` exist).
2. Coupling invariant: idle = root view ∧ child view over one world. Parts: `ready.Nodup`; a fiber is in `ready` iff its entry is at a ready position; join-protocol state (not registered, or registered with cell `ci` and handle `hd`) that links the child `done` step to the root position; spec bookkeeping `events(out) ++ (specRun r q rest).1 = (specRun r [] s).1` with the queue state equal to the spec contents `q`.
3. The `MultiFiber.Spec` instance from 1 and 2, then `concSeqSpec_proven`.
