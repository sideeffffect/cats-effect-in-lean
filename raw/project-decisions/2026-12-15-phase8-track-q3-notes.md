# Phase 8 batch 8.8, track Q3: exact blocking states, missing segments, frame problem (2026-12-15)

Source: own work of the track Q3 agent. Lean modules `CatsEffectInLean/Proofs/Phase8/QueueChild.lean`
(changed) and `CatsEffectInLean/Proofs/Phase8/QueueSegs.lean` (new, heavy: `import Lean`; `HeavyProofs`,
`heavyModules`; 17 s, about 1.8 GB).

## Result

- Review 27 N6: `offer_full_bounded_blocks` and `take_empty_blocks` now end in exact states
  (`offerBlocked`, `takeBlocked`): new deferred cell at `h.deferreds.length` with the callback
  `(h.handles, h.conts.length)`, new cont cell at `h.conts.length` in state `waiting` for fiber 1,
  `handles + 1`, the queue state lists the deferred in `offerers` / `takers`, the child's continuation
  stack, finalizer (`cleanupOffer` / `cleanupTake`) and `out` are stated. `*_facts` keep the old 8-field form.
- New segments (`QueueSegs`, all over a free frame):
  - child start `childNew_resume`; child end `child_end_none`, `child_end_initial` (join cell
    `initial` → result), `child_end_waiting` (cell `waiting` → result, root woken: `ready ++ [.fiber 0]`);
  - `cede`: `cede_seg`, `cede_mcstep`, `cede_resume` (any heap `H`);
  - root join positions `jp1` .. `jp8` one `MStep` each (`j0_jp1` .. `jp7_jp8`), free cell index `c`
    and handle `hd`; child done at `jp1` .. `jp4` (`jp*_done`, `joinReg` returns `Right`); cell result
    at `jp5` .. `jp7` (`jp*_res`);
  - drain: `dr_some`, `dr_none`, `dr_loop` (induction over the contents; needs size field = `q.length`);
  - Synchronous: `s_tryOffer` (false), `s_tryTake` (none), `s_size` (0), `s_offer_blocks`,
    `s_take_blocks` (exact end states);
  - root start to `joinNext` for each kind: `root_init_boundedConc` (hypothesis: not
    `bounded && cap == 0`, the `require` of `mkAbs`), `root_init_unboundedConc`,
    `root_init_droppingConc`, `root_init_circular`, `root_init_synchronous`.
- `std.Queue.Concurrent.seqSpec` and `std.Queue.Async.seqSpec` stay open. No real-library check (nothing
  new proven about the rows). No counterexample found.

## Blocker: the frame problem of the Spec instance

Both fibers append to the shared lists `conts` and `handles` (child: blocking `offer` / `take`; root:
`ioCont` and `joinReg`). A preemption between an allocation of one fiber and its suspend lets the other
fiber append its own cell. So a state in the middle of a segment is not an instance of a segment that
is stated with `h.conts ++ [cell]` and `h.handles + 1`.

Plan for the next track:

1. State each position with the cell index and the handle as free variables, and the shared lists with
   free suffixes (`conts = P ++ cell :: E`); state only what the step reads.
2. Idle predicate = root view ∧ child view over one world.
3. Robustness lemma per segment step: the step keeps the other fiber's view (like `SingleFiber` Param).
4. Positions: every op step of the child (about 150 with all kinds), 8 root positions.
5. Invariant: size field = `q.length`; at the halt, events = `specRun` and the summary is blocked or done.

States before the child's first allocation touch only the child's own fields (`refs`, `out`,
`deferreds`), so they can be absorbed.

## Lean findings

- `autoImplicit` binds an unknown name (`intMax` without the `QueueFactory.` prefix, `newIO`) as a new
  variable. The statement then means something else, and `rfl` can hang. Use `set_option autoImplicit false`
  in proof modules.
- `rfl` between `rootIO k …` and a restated closure, or a closure id with a large concrete number
  (`intMax`, cap 1), makes Lean evaluate `valToNat` on huge numbers: hang or very large terms. Unfold
  `rootIO` and `QueueFactory.newIO` with `simp only` and keep `cap` free.
- A stuck `decide P` in a run is decided by a hypothesis `¬ P` (for `mkAbs`: `¬ (Kind.bounded ==
  Kind.bounded && cap == 0) = true`).
- `chain_eq`: run `msym_run_q n` to a metavariable target to get the exact step count, then close the
  list form by `cases rest <;> rfl`. A target with `tryTakeIO o` needs `unfold … QueueFactory.tryTakeIO;
  rw [hf]; rfl` first.
- `cede_resume`: the two normal forms differ (`List.rec` vs `scriptIO`); use `Eq.trans` with a
  metavariable, `msym_eq`, then `cases rest <;> rfl`.
