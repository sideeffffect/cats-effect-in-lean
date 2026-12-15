# Phase 8 batch 8.10, track Q5: remaining frame forms and the coupling design (2026-12-15)

Source: own work of the track Q5 agent. Branch `feat/queue-seqspec-proof-q5`, from `7fce046`.

## Goal

Prove `std.Queue.Concurrent.seqSpec` (`Props.Phase7.Queue.concSeqSpec`): frame forms of the remaining segments, the coupling invariant (review 29 N7), the `MultiFiber.Spec` instance.

## Result

Not proven. The row stays open. Step 1 (frame forms) is complete. Step 2 has its reusable parts (frame lemmas, spec bookkeeping) and a full design. Step 3 is not started.

## New modules

- `Proofs/Phase8/QueueFam2.lean` (heavy, import Lean, 24 s): 33 family chains and lemmas.
  - Child (`CFr`): `cede_F`; `Synchronous` `s_tryOffer_F`, `s_tryTake_F`, `s_size_F`, `sOfferA_F`/`B`/`C` (cut after 13 and 2 steps), `sTakeA_F`/`B`/`C` (cut after 12 and 2 steps); end of script `end_none_F`, `end_init_F`, `end_wait_F` (one step each).
  - Root while the child is live (`RFr`): `j0_jp1_F`, `jp3_jp4_F`, `jp4_jp5_F`, `jp5_jp7_F`, `jp7_jp8_F`.
  - Root after the child is done (`PFr`): `j0_done_F`, `jp4_done_F`, `jp7_res_F`, `jn_cn_F`, `cn_dr_F`, `dr_some_F`, `dr_none_F`.
  - Root before the child exists (`AFr`): `root_init_*_F` for the 5 kinds.
  - `run()` at a new frame: `childNew_resume_F`, `rootWokenG_resume`.
  - Tactic `fsym_step`: one symbolic step for an `MStep` goal.
- `Proofs/Phase8/FamFrame.lean` (heavy, no `import Lean`, 0.4 s): `pauseEntry` (the entry that a preemption or an auto-yield writes back); `trC_eq`, `trC_fibers`, `trC_heap`, `trC_at`, `trR_*`, `trP_eq`, `trA_eq`; `trC_resume`, `trR_resume`, `trP_resume`, `trA_resume` (`run()` of a paused entry at a later world gives the same family at the new frame; for the child, with any callbacks on its entry).
- `Proofs/Phase8/QueueSpecSteps.lean` (light): `BK` (trace so far ++ spec of the rest = spec of the script; flags agree), `bk_init`, `bk_step`, `bk_block`, `bk_end`, `events_cons_ev`, `events_drainedOut`.

## Findings

1. The root reads the child at exactly three positions: `j0` (`joinNext`, the child's outcome), `jp4` (`joinReg`, the outcome; the registration is the same step), `jp7` (`contGet`, the join cell; the CAS, `suspended := true` and `IO.endFiber` are one step). All other root steps read no child data. So each root chain either has no precondition or starts at one of the three positions (review 29 N7: no precondition can become false in the middle of a chain). `jp1_done`, `jp2_done`, `jp3_done`, `jp5_res`, `jp6_res` (track Q3) are not needed: a root at `jp1`..`jp3` or `jp5`, `jp6` goes on to `jp4` or `jp7` and reads there.
2. The root start reaches `joinNext` in 4 steps; the 4th step is the `start` of the child. So there is no root position between the fork and `j0`. Before the fork all families are transparent over `AFr`.
3. The child's `done` is the first step from the boundary `cBV o sv []`: each end chain has one step. It reads the callbacks of the entry; `fsym_run` cannot use the precondition `w.cbs = []` because the stuck subterm is inside a data field of the result, not a blocker of the dispatch. Solution: `fsym_step` on the frame after `subst` of the callbacks.
4. Transparency gives more than the chain needs: `trC_eq` (the shared fields of a transparent child family are the frame's), so a step between two transparent families changes no shared field. Only the steps into a cut family change shared fields: `conts` append (`ioCont`), `handles + 1` (`deferredReg`, `joinReg` with the callback on the child entry), the own cell write at `contGet`, and the child's `done` (join cell, trace, ready list, root entry).
5. Cells are owned: the child's cells have `fiber = 1` (`cellC`), the root's cell has `fiber = 0` (`cellC_ne_root`). A fiber writes only its own cell, except the child's `done`, which writes the join cell `ci`. So `HasCell c` (child) and `conts[ci] = cell0` (root) survive the other fiber's steps, and `c ≠ ci`.
6. `cell0 = cellInit` (`rfl`): the root's new join cell is the `initial` cell of `end_init_F`.
7. Lean: `rw [h]` with `h : specOp r q op = none` inside `specRun`'s dependent match loses the inner `match op`; prove `specRun_cons_none` with `cases op <;> simp only [specRun, h, blockEvs]`. A record literal `{ f x with ... }` needs parentheses or a `let`; `fun φ => ({ fib := ..., ...}, ...)` in a theorem type gave a parse error, a helper `def` (`rootEnd`) avoids it.

## Coupling invariant (design for track Q6)

Fixed data: object `o` with `DecQ o k cap 0` (or `DecS o 0`), rule `r = ruleOf k`, script `s₀`, `ss = s₀.map Op.toVal`. State value `svOf q` = `stQ q q.length` (AbstractQueue) or `sv0` (`Synchronous`, `q = []`).

Child local states (entry `fs[1]` when idle; the live state when running):
- `new`: `fs[1] = childNew o ss cbs` (any `cbs`), `.fiber 1 ∈ ready`, `refs = [svOf []]`.
- `at F w`: `F` on a child chain (`OnF`), not its end, transparent; `BK r s₀ out q rest` for the chain's start boundary; idle: `fs[1] = { pauseEntry (F w) with callbacks := cbs }`, `.fiber 1 ∈ ready`, owned fields of the world = owned fields of `F w`.
- `ceded`: idle only: `fs[1]` = the `cedeF` entry with `resumeTag := cedeR`, in `ready`.
- `blocked`: the end state of a `C` chain (`takeD`, `offerD`, `sTakeD`, `sOfferD`) with any callbacks; not in `ready`; `events out = (specRun r [] s₀).1`, flag `true` (`bk_block`).
- `done`: `fs[1] = childDone`, not in `ready`; `BK r s₀ out_child q []` for the final contents `q`.

Root local states:
- `A F w` (before the fork, `AFr`), `R F w` (child live, `RFr`, chains of finding 1), `wait ci hd` (`jp8`: `fs[0] = rootWaitG o rt ci hd`, not in `ready`), `woken` (`rootWokenG`, in `ready`), `P F w` (child done, `PFr`), `done` (`rootDone`).

Join protocol (ties the two): `pre` (root before `jp3`; child callbacks `[]`); `cell ci` (root at `jp3`/`jp4`, `conts[ci] = cell0`, callbacks `[]`); `reg ci hd` (root at `jp5`..`jp7`, `conts[ci] = cell0`, callbacks `[(hd, join ci)]`, `1 ≤ hd`); `wait ci hd` (`conts[ci] = cellWait`); `res ci` (child done after the registration: `conts[ci] = cellRes`; root at `jp5`..`jp7` or woken); `post` (child done, root in `PFr`). Plus: `ready.Nodup`, `ready ⊆ {fiber 0, fiber 1}`, membership as above, `broken = none`, `timers = []`, `1 ≤ handles`, `fs.length = 2` after the fork with `fs[0].id = 0`, `fs[1].id = 1`.

Obligations, with the lemmas that cover them:
- `init`: the `Sched.init` world: root `new` (resume: `QueueSegs.init_resume`, then `root_init_*_F`).
- `step`, child at `F w`: `onF_next`; inner step: `trC_eq` (no shared change) keeps the root view; cut steps: finding 4 and 5 lemmas; ends: next chain by the head op of `rest` (`QueueFam`, `QueueFam2`), `bk_step`; `cede`: `cede_mcstep`, `goodRes_of_mCStep`; `C` end: `.suspended`; end chains: protocol transition (`end_none_F`, `end_init_F`, `end_wait_F`). Auto-yield: `pauseEntry`.
- `step`, root at `F w`: chains of finding 1; at `jp4`/`j0`/`jp7` the branch is chosen by the child's outcome or the cell (the protocol says which one holds); `PFr` chains to `dr_none_F`.
- `preempt`: `pauseEntry`, same as auto-yield.
- `resume`: `trC_resume`, `trR_resume`, `trP_resume`, `trA_resume`, `childNew_resume_F`, `QueueSegs.cede_resume`, `rootWokenG_resume`.
- `done`: only `rootDone` after `dr_none_F`: `bk_end`.
- `blocked`: root `wait`, child `blocked` (all other combinations have a ready fiber or a root outcome): `bk_block`; `timers = []`.

## Remaining gap (precise)

1. The child chain set as one predicate (about 30 chain kinds, parameters `q`, `rest`, `c`, `hd`) with the "end of chain → next position" lemma for each kind, and the spec-matching facts per op (`specOp r q op` equals the events and contents of the chain's end; per kind and branch).
2. The root chain set and its next-position lemma (finding 1).
3. The `run`/`idle` predicates from the design above and the 8 obligations; then `concSeqSpec_proven` via `MultiFiber.outcomes_of_spec`.

Size estimate: 1500–3000 lines, mostly case analysis; no new tactic needed.
