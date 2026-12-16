# Phase 8 tracks P, P2, P3, P4, Q, Q2, Q3 and Q4 (and later Q tracks): settling open entries by proof (2026-12-14)

> Sources: Lean model and proofs (`Proofs/Phase8/SyncHandoff*.lean`, `SingleFiber*.lean`, `SeqEnv.lean`, `SymRun.lean`, `MutexSeqSpec.lean`, `SemSeqSpec.lean`, `ACEnv.lean`, `SymRunAC.lean`, `ACSeq*.lean`, `MultiFiber.lean`, `MChain.lean`, `MSymRun.lean`, `JoinRoot.lean`), `spikes/mutex-seq/MutexSeqCheck.scala`, `spikes/sem-seq/SemSeqCheck.scala`, `spikes/atomiccell-seq/AtomicCellSeqCheck.scala`, Cats Effect v3.7.1 `std/shared/src/main/scala/cats/effect/std/Queue.scala:139-148, :274-290, :347-353`, the real-library check `spikes/sync-handoff/HandoffCheck.scala`
> Raw: [Review batch 36 notes](../../raw/project-decisions/2026-12-16-review-batch-36-notes.md), [Review batch 35 notes](../../raw/project-decisions/2026-12-16-review-batch-35-notes.md), [Track Q10 notes](../../raw/project-decisions/2026-12-16-phase8-track-q10-notes.md), [Review batch 34 notes](../../raw/project-decisions/2026-12-16-review-batch-34-notes.md), [Track Q9 notes](../../raw/project-decisions/2026-12-16-phase8-track-q9-notes.md), [Review batch 33 notes](../../raw/project-decisions/2026-12-16-review-batch-33-notes.md), [Track Q8 notes](../../raw/project-decisions/2026-12-16-phase8-track-q8-notes.md), [Review batch 32 notes](../../raw/project-decisions/2026-12-16-review-batch-32-notes.md), [Track Q7 notes](../../raw/project-decisions/2026-12-16-phase8-track-q7-notes.md), [Review batch 31 notes](../../raw/project-decisions/2026-12-16-review-batch-31-notes.md), [Review batch 30 notes](../../raw/project-decisions/2026-12-15-review-batch-30-notes.md), [Review batch 29 notes](../../raw/project-decisions/2026-12-15-review-batch-29-notes.md), [Review batch 28 notes](../../raw/project-decisions/2026-12-15-review-batch-28-notes.md), [Review batch 27 notes](../../raw/project-decisions/2026-12-15-review-batch-27-notes.md), [Review batch 26 notes](../../raw/project-decisions/2026-12-15-review-batch-26-notes.md), [Track Q continuation notes](../../raw/project-decisions/2026-12-15-phase8-track-q-continuation-notes.md), [Track Q notes](../../raw/project-decisions/2026-12-15-phase8-track-q-notes.md), [Review batch 25 notes](../../raw/project-decisions/2026-12-15-review-batch-25-notes.md), [Track P4 notes](../../raw/project-decisions/2026-12-15-phase8-track-p4-notes.md), [Review batch 24 notes](../../raw/project-decisions/2026-12-15-review-batch-24-notes.md), [Track P3 AtomicCell proof notes](../../raw/project-decisions/2026-12-15-phase8-track-p3-atomiccell-proof-notes.md), [Track P2 Mutex proof notes](../../raw/project-decisions/2026-12-14-phase8-track-p2-mutex-proof-notes.md), [Track P2 Semaphore proof notes](../../raw/project-decisions/2026-12-14-phase8-track-p2-semaphore-proof-notes.md), [Track P ranking](../../raw/project-decisions/2026-12-14-phase8-track-p-ranking.md), [Track P proof notes](../../raw/project-decisions/2026-12-14-phase8-track-p-proof-notes.md), [review batch 22 notes](../../raw/project-decisions/2026-12-14-review-batch-22-notes.md)

## Overview

Phase 8 step 4 (decision 73): settle open registry entries by proof. Track P ranked the 94 open entries, then proved the top one.

Result of track P (batch 8.2): **`std.Queue.Synchronous.tryHandoff` is proven** (`Proofs.Phase8.SyncHandoff.syncHandoff_proven`).

Result of track P2 (batch 8.3): **`std.Mutex.lock.seqSpec` is proven** (`Proofs.Phase8.MutexSeq.mutexSeqSpec_proven`) and **`std.Semaphore.seqSpec` is proven** (`Proofs.Phase8.SemSeq.semSeqSpec_proven`, heavy module), each for all scripts and all schedules (the Semaphore also for all permit counts `k`).

Result of track P3 (batch 8.4): **`std.AtomicCell.seqSpec` is proven** (`Proofs.Phase8.ACSeq.acSeqSpec_proven`, heavy modules) for both implementations, both factories, every initial value and every script in the domain (effects that cede any number of times), over all schedules. The queue family (`std.Queue.{Concurrent,Async}.seqSpec`, `std.Queue.twinSeq`, `std.Dequeue.seqSpec`, `std.PQueue.seqSpec`) stays open: see [Limits](#limits).

## Ranking

Criteria: (a) value (twin or invariant above a docs sentence), (b) evidence from the batch 8.1 search, (c) feasibility.

| # | Entries | Feasibility | State |
|---|---|---|---|
| 1 | `std.Queue.Synchronous.tryHandoff` | one fixed schedule, no user code, one free value | **proven** |
| 2 | `std.Mutex.lock.seqSpec` | scripts of any length, all schedules | **proven** (track P2) |
| 3 | `std.Semaphore.seqSpec` | as 2, plus free permit counts | **proven** (track P2) |
| 4a | `std.AtomicCell.seqSpec` | as 2–3, plus user functions with free ids and effects that cede | **proven** (track P3) |
| 4b | Queue, Dequeue, PQueue `seqSpec`, `std.Queue.twinSeq` | the script runs in a child fiber that the root joins: two fibers | open (needs a two-fiber lemma) |
| 5 | race/timeout no-leak entries | race invariant parts S, F3, F4, H, P1, P2, C | open |
| 6 | `*.noPoll` (guarantee, bracket) | finalizer-stack invariant (each finalizer pushed once, popped once, run once) plus S and H | open |
| 7 | MonadCancel laws on IO | a simulation between two runs for every `fa` | open |
| 8 | std safety entries | H plus a control invariant per mirror | open |
| 9 | liveness and completion | 8 plus a progress argument | open |

Full reasons: the raw ranking note.

## Method for a fixed run with a free value

The statement fixes the schedule (`[]`) and quantifies over the element `x` and the fuel. The proof is a chain of explicit states.

1. **Print the run.** `scripts/sync_handoff/Gen.lean` runs the model with a marker value and prints every state with `x` free. It prints every closure id as `2 * valToNat (V) + 1` (lib) or `2 * valToNat (V)` (user).
2. **Generate.** `scripts/sync_handoff/build.py` writes `SyncHandoffA.lean` (65 steps) and `SyncHandoffB.lean` (75 steps): one theorem per step, the chain, and the observation of the last state.
3. **Close each step** with `step_norm` (`SyncHandoffTactic.lean`). It keeps the user env abstract, evaluates with kernel whnf up to each closure call, and rewrites the call with the codec roundtrip lemma `henv_callV_lib`.
4. **Fuel.** `obs_of_chain`: with schedule `[]` only the listed states are reachable for any fuel, and only the last is halted.

Cost: about 70 s and 1.8 GB for all three modules. Heavy modules since track K (2026-12-15): `SyncHandoffTactic` imports Lean, and the Lean library in the default target broke the nanoda kernel of `lake check --paranoid` ([proof hygiene](../lean/proof-hygiene-and-agent-tooling.md#no-import-lean-in-the-default-target-track-k-2026-12-15)). The registry entry is in `RegistryHeavy.lean`.

Kernel facts behind this method: [Kernel evaluation](../lean/kernel-evaluation.md#free-variables-and-closure-ids-track-p-phase-8).

## Method for scripts of any length over all schedules (track P2)

The statement quantifies over the script and over all `PChoice` schedules. The proof has three parts.

1. **Single-fiber schedule lemma** (`SingleFiber.outcomes_of_good`, generic). With one fiber, a preemption only puts the fiber in the ready list, and the next `pick` resumes it. So it is enough to follow one run, written as families of states that take the resume tag and the fiber-table entry as parameters (`Param`). The user gives a chain from the start to a boundary family, and from each boundary family a nonempty chain (`RunF1`) to the next boundary family or to an end family (`Term`).
2. **Segments over free data.** A boundary family has the rest of the script, the `Deferred` table and the trace as free variables. One segment per op (and per branch) is a theorem for all values of these variables. Mutex: `initSeg` (2 steps), `lockSeg` (20 steps), `nestedSeg` (29 steps, blocked), `emptySeg` (1 step).
3. **The tactic `sym_run n`** (`SymRun.lean`) proves a segment. It evaluates each run-loop step with the kernel, keeps the dispatcher and the closure decoders abstract, and rewrites each blocker (dispatcher call, decoder call, stuck `Decidable` instance, a test that `simp` decides). A hypothesis of the goal can decide a `Decidable` instance (for example `h : m + 1 ≤ p`).

The boundary predicate relates the trace to the specification (`mutexSpec`, `semSpec`). Cost: `MutexSeqSpec.lean` about 3 min and 2.0 GB (`HeavyProofs` since track K: `SymRun` imports Lean; its recursive functions use `fuelFix`, no `partial def`); `SemSeqSpec.lean` 4:40 min and 2.5 GB (`HeavyProofs`, decision 69).

Semaphore specifics: a boundary family has `p` permits and no waiter (a waiting acquire blocks the only fiber for ever). There are 14 segments: one per op and branch. The argument `n` is split into `0` and `m + 1`, and `m + 1 ≤ p` (or its negation) is a hypothesis of the segment; `sym_run` uses it to decide `if n ≤ permits`.

Kernel facts behind this method: [Kernel evaluation](../lean/kernel-evaluation.md#symbolic-runs-over-families-track-p2-phase-8).

## Track P3: user functions and cede (AtomicCell)

`std.AtomicCell.seqSpec` has user code (a behaviour table: `+n`, raise, effects that emit a marker, cede `j` times, then succeed or raise) and two implementations. Additions to the track P2 method:

1. **Cede.** A `cede` of the only fiber yields, and the next `pick` resumes it with `CedeR`. `CStep` and `RunF.cede` make this one more step kind; the schedule lemma has a new invariant case (`Inv.cready`). `SingleFiber.halts_of_good` is the halt form (`(runOn …).halt = some h`) of the lemma.
2. **Free function ids.** The op argument `.fn f` keeps `f` free, with the hypothesis `hf : BH.ofId? f = some h` and `¬ isLibId f`. The tactic rewrites the decoder call with `hf`.
3. **Any number of cedes.** An effect with `j + 1` cedes runs to the cede loop `CF L j` (the state at `cede *> effStep j`, `L` the other fields). `cfStep` (one turn, for all `L`) and `cfLoop` (induction on `j`) cover the loop; the end of the behaviour is a separate run. The segment unifies `L` from the run (`cfLoop ⟨_, …, _⟩`).
4. **Profiles.** `sym_run` takes a `Profile` (dispatch family and lemmas); `sym_run_ac` (`SymRunAC.lean`) is the profile of `envB` (`ACEnv.lean`, decoder copies with equality proofs `go_succP`, `go_libP`, `go_userP`).
5. **Layout.** `ACSeqStep.Segs k` lists the segments of one implementation; `acSeqSpec_of_segs : Segs 0 → Segs 1 → acSeqSpec` (light). `ACSeqK0`, `ACSeqK1` (23 segments each) and `ACSeqSpec` are heavy modules (decision 69).

## Track P4: the schedule lemma for any number of fibers (batch 8.5)

`Proofs/Phase8/MultiFiber.lean`, `outcomes_of_spec`: every observation in `outcomesP` (all fuel, all `PChoice` lists) satisfies `Q` if a `Spec` holds. A `Spec` has two predicates and six obligations:

- `run x t`: a good running state. `idle fs h`: a good world between two tasks (fiber table `fs`, heap `h`).
- `init`: the world of `Sched.init` is good.
- `step`: one iteration of a good running state, for all counters, is good (`GoodRes`): a good running state, or a good world after the task ends. Never `fatal`, `uncaught` or `aborted`.
- `preempt`: a preemption (not at `EndFiber`) gives a good world.
- `resume`: in a good world where the root has no outcome, each ready task is a fiber task, and its `resume` is good.
- `done` and `blocked`: a halt satisfies `Q`. `blocked` also gives "no timers" (only the blocked halt needs it).

Limit (review batch 25, N1): `blocked` demands `timers = []` in every good world with no root outcome and an empty ready list, and `resume` demands that every ready task is a fiber task. `Sched.tick` advances time in such a world when timers exist and adds `.timer` tasks. So a program that waits on a timer (`IO.sleep`, a timeout) has no `Spec`. The queue-family harnesses use no timers.

The lemma does the scheduler part once: any ready task, any preemption, auto-yield, the end of a task, the halt checks. It does not count fibers.

Non-vacuity: `sfSpec` builds a `Spec` from the hypotheses of `SingleFiber.outcomes_of_good`, and `outcomes_of_good_via_spec` proves the single-fiber lemma from the new one. Toolkit: `MStep` (`SingleFiber.Step` without `chkRun`), `goodRes_of_mStep`, `goodRes_of_mCStep`.

Module status: heavy (`HeavyProofs`, `heavyModules`), because it imports `SingleFiber`, which is heavy since track K. Build 1.7 s, 0.8 GB; no `partial` constant.

Not done: a `Spec` instance for the queue harness (start one child, then join it). See [Limits](#limits).

## Track Q: the root side of start-then-join (batch 8.6)

`Proofs/Phase8/JoinRoot.lean` proves the root part of the Queue harness join for any frame (free root resume tag, idle fiber entry, child entry, heap). The root entry itself is fixed (`rootF`: `joinNext` at top level, continuation `runTerminusK` only, no finalizers, empty object stack, empty mask), and the fiber table is exactly `[g, c]` (review batch 26):

| Theorem | Path |
|---|---|
| `j0_to_j8` | child not done: 8 `MStep`s to `contGet` suspended; one new cont cell (`waiting`), `handles + 1`, callback `(h.handles, join s)` on the child |
| `rootWoken_resume` | `resume` after the callback woke the root: `joined (0, a)`, then `joinNext` on `[]` |
| `j0_done` | child done before the join: `joined` at once |
| `jn_to_cn` | empty join list, done child: the cancel list is empty; the drain (kind-specific) starts |

Tools: `MChain` (chains of `MStep`), `msym_run n` (the `sym_run` driver for the queue environment; builds `MStep` proofs, stops at an explicit target), `msym_eq` (one equation, for example a `resume`). All three modules are heavy.

Still open: the child side (each queue kind's script as `MStep` chains with a free frame for `conts`, `handles`, `ready`), the coupling invariant (callback registered, cell state, ready list), the `Spec` instance, and decoder copies with equality proofs for a free capacity. The rows `std.Queue.{Concurrent,Async}.seqSpec`, `std.Dequeue.seqSpec`, `std.PQueue.seqSpec`, `std.Queue.twinSeq` stay open. The `twinSeq` unbounded pair stays a candidate: a reproducer needs about 2^31 list cells (about 48 GB), above the 20 GB memory rule.

Continuation (child side probe, scratch files only: not in the repository and not checked by CI; review batch 26): a child `offer` on `boundedConc 1` runs by `msym_run` with a free frame (9 steps; needs `unlistV_listV` in the profile). With a free capacity the run does not finish (33 GB after 6 min): the queue object id with a free `cap` blocks `Obj.ofId?` and `famOf`. **Blocker** (solved in batch 8.7, track Q2, see below) for the rows over all capacities: an abstract queue-object decoder in the symbolic run (as `decM` / `decB` for Mutex and Bracket), with an equality proof for the real decoder. A single concrete instance (one `k`, one `s`) is cheaper with the certificate method (`outcomesP_iff_of_cert`) than with a `Spec`.

## Track Q2: the queue decoder and child segments (batch 8.7)

The free-capacity blocker of track Q is solved without a change of the tactic. The queue object is a free id `o`; its two decoder equations (`QueueDec.DecQ`: `Obj.ofId? o = some (.abs k cap 0)`, `famOf o = some .abs`) are hypotheses of the goal, and `msym_run` rewrites each decoder call with them. `QueueDec.decQ_objId` proves the equations for the real object `objId k cap s` for every `k`, `cap`, `s` (light module; also `decS_syncObjId` for `Synchronous`). No decoder copy.

`Proofs/Phase8/QueueChild.lean` (heavy, 48 s, 1.7 GB) proves child op segments with a free frame (resume tag, callbacks, fiber table, heap except `refs`), free `cap` and free contents:

| Theorem | Op and branch |
|---|---|
| `probe_offer_cap1`, `probe_offer_cap` | review 26 probe, committed: `offer` on `boundedConc 1` and on `boundedConc cap` (`0 < cap`), real object id |
| `offer_room`, `tryOffer_room` | room (`n < cap`), any kind |
| `tryOffer_full_bounded`, `offer_full_dropping`, `tryOffer_full_dropping` | full, contents unchanged |
| `offer_full_circular`, `tryOffer_full_circular` | full circular buffer: head dropped, element appended |
| `take_some`, `tryTake_some`, `tryTake_none`, `size_op` | take side |
| `offer_full_bounded_blocks`, `take_empty_blocks` | the child suspends; no task enqueued |

Still open for `std.Queue.Concurrent.seqSpec`: the end of the script (the child `done` runs the join callback), `cede`, the `Synchronous` segments, the root join paths where the child finishes during the join, the root drain loop, the coupling invariant and the `Spec` instance. Lean findings: [kernel evaluation](../lean/kernel-evaluation.md#queue-decoder-and-child-segments-track-q2-phase-8).

Review batch 27 ([review](../../review/2026-12-15-review-batch-27.md)): the decoder equations are discharged for the real object id with no copy and no hidden assumption; the segments are over free data. Fixed parts of the frame: the child entry `childF` (id 1, `runTerminusK` only, no finalizers, empty mask) and `refs = [stQ q n]` (no takers, no offerers); the size field `n` is not tied to `q.length`. The two blocking segments end in `∃ T` with 8 fields; `refs`, `deferreds`, `handles`, `conts` and callbacks of `T` are not stated, and the coupling invariant will need them (N6). Queue rows stay open; last verdicts stand.

## Real-library check

`spikes/sync-handoff/HandoffCheck.scala` runs the same two programs on a FIFO executor (the schedule `[]`), for 225 element values and `null`.

- v3.7.1: A 225/225, B 225/225, null passes, `CHECK OK syncHandoff`.
- series/3.x (`3.7.1-89-de84c01`): same.
- Random `TestControl` seeds (not covered by the statement): 998/2000 hand over in each run; in the others the `try*` fiber runs before the partner waits.

`spikes/mutex-seq/MutexSeqCheck.scala` runs all 511 scripts of length 0..8 over `lock` / `lockNested`:

- v3.7.1: FIFO 511/511, `TestControl` (4 seeds) 2044/2044, default runtime 511/511, `CHECK OK mutexSeqSpec`.
- series/3.x (`3.7.1-89-de84c01`): same.

`spikes/sem-seq/SemSeqCheck.scala` runs all scripts of length 0..3 over 12 Semaphore ops (n in 0..2), for k in 0..2 (5655 runs):

- v3.7.1: FIFO 5655/5655, `TestControl` (2 seeds) 11310/11310, default runtime 5655/5655, `CHECK OK semSeqSpec`.
- series/3.x (`3.7.1-89-de84c01`): same.

`spikes/atomiccell-seq/AtomicCellSeqCheck.scala` runs the `seqProg` harness for k in 0..1, fac in 0..1, init in {0, 5}, scripts of length <= 3 over 15 ops and <= 2 over all 25 ops (32288 runs):

- v3.7.1: FIFO 32288/32288, `TestControl` (2 seeds) 64576/64576, default runtime 32288/32288, `CHECK OK acSeqSpec`.
- series/3.x (`3.7.1-89-de84c01`): same.

`TestControl.executeEmbed` without a seed is not FIFO (random TestContext seed). Use an own FIFO executor or difftest replay mode for the schedule `[]`.

## Track Q3: exact blocking states, missing segments (batch 8.8)

Review 27 N6 is closed: `offer_full_bounded_blocks` and `take_empty_blocks` end in exact states (`QueueChild.offerBlocked`, `takeBlocked`: new deferred and cont cell, handle, queue `offerers`/`takers`, continuation stack, finalizer).

`Proofs/Phase8/QueueSegs.lean` (heavy, 17 s, 1.8 GB) adds the missing segments over a free frame:

| Theorems | Segment |
|---|---|
| `childNew_resume`, `child_end_none`, `child_end_initial`, `child_end_waiting` | child start; child `done` with no callback, join cell `initial`, join cell `waiting` (root woken) |
| `cede_seg`, `cede_mcstep`, `cede_resume` | child `cede` (any heap) |
| `j0_jp1` .. `jp7_jp8`, `jp1_done` .. `jp4_done`, `jp5_res` .. `jp7_res` | root join one step at a time (free cell index, handle); child finishes during the join |
| `dr_some`, `dr_none`, `dr_loop` | root drain loop (induction; size field = `q.length`) |
| `s_tryOffer`, `s_tryTake`, `s_size`, `s_offer_blocks`, `s_take_blocks` | `Synchronous` ops |
| `root_init_boundedConc` .. `root_init_synchronous` | root start up to `joinNext`, each kind |

Still open: the coupling invariant and the `Spec` instance. **Blocker (frame problem)**: both fibers append to `conts` and `handles`. A preemption between one fiber's allocation and its suspend lets the other fiber append a cell, so mid-segment states do not match segments stated with `h.conts ++ [cell]`. Plan: free cell indices and handles, free list suffixes (`conts = P ++ cell :: E`), idle predicate = root view ∧ child view, a robustness lemma per step (like `SingleFiber` Param); about 150 child positions. Both queue `seqSpec` rows stay open. Lean findings: [kernel evaluation](../lean/kernel-evaluation.md#queue-segments-and-the-autoimplicit-trap-track-q3-phase-8).

Review batch 28 ([review](../../review/2026-12-15-review-batch-28.md)): N6 closed; the segments are over free data; placement correct; the `root_init_boundedConc` hypothesis is exactly the `mkAbs` guard (`Queue.scala:515`); the frame-problem gap and plan are accurate. Fixed (not free) parts, to state in the `Spec` instance: child entry `childF` (id 1, only `runTerminusK`, no finalizers, empty mask); one state cell `refs = [stQ q n]`; exactly one join callback in `child_end_initial`/`child_end_waiting`; a two-entry fiber table with the root at index 0 (`child_end_waiting`, `jp*_done`); `n = q.length` for `dr_loop`; the `Sched.init` heap for `root_init_*`. Plan additions: `ready` and `trace` are written by both fibers (per-fiber views); the `boundedConc 0` root path (the `require` throws before `start`) needs a case or a harness precondition. Queue rows keep their verdicts.

## Track Q4: family chains against the frame problem (batch 8.9)

Not proven; both queue `seqSpec` rows stay open. The frame problem of track Q3 is solved for the child ops and the root join.

- `ConcAny` needs `1 ≤ cap` for `boundedConc` (`ConcKeep`), so the `boundedConc 0` path (review 28, N5) is outside the row.
- **Family chains** (`Proofs/Phase8/FamChain.lean`, heavy): each middle state is a family (a function of a frame). A family is transparent (`TrC`, `TrR`) if the family at a changed frame equals the old state with the changed shared fields. A preemption then leaves the fiber on the same chain. Child frame `CFr`: resume tag, callbacks of its entry, fiber table, heap; the child owns `refs`, `out`, `deferreds`. Root frame `RFr`: resume tag, both table entries, heap.
- **Cuts at allocations**: a state that stores `conts.length` or `handles` is not transparent. The chain is cut there; the next part has the index free (`c`, `hd`) and the precondition `H.conts[c]? = some cell`.
- `Proofs/Phase8/QueueFam.lean` (heavy, about 60 s): 11 non-blocking child ops; `take` on empty (`takeA_F`, `takeB_F`, `takeC_F`); `offer` on a full bounded queue (`offerA_F`, `offerB_F`, `offerC_F`); root join `jp1` → `jp8` (`jpA_F`, `jpB_F`, `jpC_F`).
- **Still missing**: frame forms of the Synchronous ops, `cede`, child start/end, done-during-join, drain and root start; the coupling invariant (root view ∧ child view, `ready.Nodup`, ready entries = fibers at ready positions, join-protocol state, spec bookkeeping); the `Spec` instance. Lean findings: [kernel evaluation](../lean/kernel-evaluation.md#family-chains-and-fsym_run-track-q4-phase-8).

## Track Q5: remaining frame forms and the coupling design (batch 8.10)

Not proven; both queue `seqSpec` rows stay open. Step 1 (all segments in frame form) is complete; step 2 has its reusable parts and a design; step 3 (the `Spec` instance) is not started.

- `Proofs/Phase8/QueueFam2.lean` (heavy, 24 s): `cede`, the `Synchronous` ops (blocking `offer`/`take` cut at the two allocations), the three end-of-script steps, the root while the child is live (`RFr`), the root after the child is done (`PFr`: done-during-join, drain), the root start (`AFr`, 5 kinds), `run()` of the new child and of the woken root at any frame. Tactic `fsym_step` (one symbolic `MStep`).
- `Proofs/Phase8/FamFrame.lean` (heavy): a transparent family's shared fields are the frame's (`trC_eq`, `trR_heap`); `pauseEntry` (the entry after a preemption or an auto-yield) and its `run()` at any later world gives the same family at the new frame (`trC_resume`, `trR_resume`, `trP_resume`, `trA_resume`).
- `Proofs/Phase8/QueueSpecSteps.lean` (light): spec bookkeeping `BK` and its moves (`bk_step`, `bk_block`, `bk_end`).
- **The root reads the child at three positions only**: `j0` (outcome), `jp4` (`joinReg`: outcome and registration in one step), `jp7` (`contGet`: CAS, `suspended`, `IO.endFiber` in one step). Every root chain has no precondition or starts at one of them, so a child step never breaks a precondition in the middle of a chain (review 29 N7). The 4th root start step forks the child and lands at `j0`.
- **Cells are owned**: child cells have `fiber = 1`, the root's has `fiber = 0`; only the child's `done` writes the root's cell. So `HasCell c` and `conts[ci] = cell0` survive the other fiber, and `c ≠ ci`.
- Coupling design (child states new / at a family / ceded / blocked / done; root states A / R / wait / woken / P / done; join protocol pre / cell / reg / wait / res / post), the lemma for each `Spec` obligation, and the precise gap: [track Q5 notes](../../raw/project-decisions/2026-12-15-phase8-track-q5-notes.md). Estimate: 1500–3000 lines of case analysis, no new tactic. Lean findings: [kernel evaluation](../lean/kernel-evaluation.md#frame-forms-and-fsym_step-track-q5-phase-8).

Review batch 30 ([review](../../review/2026-12-15-review-batch-30.md)): the Q5 lemmas state what they claim (`pauseEntry` equals the entry of `preemptRun` and `yieldX`; `trC_resume` needs the world's child-owned fields equal to the family's; `BK` moves match `specRun`). The argument for dropping the Q3 paths `jp1_done`..`jp3_done`, `jp5_res`, `jp6_res` holds: a precondition appears only on chains that start at `j0`, `jp4`, `jp7`, and `jp7_jp8_F` writes the cell in its last step (`TrR`). Review 29 N7, first half, closed. The Q4 chains `jpB_F`, `jpC_F` keep multi-step preconditions: the coupling proof must use the Q5 cuts (N4). Queue rows keep their verdicts.

## Track Q6: `std.Queue.Concurrent.seqSpec` proven (batch 8.11)

**Proven**: `QueueConcSpec.concSeqSpec_proven : Props.Phase7.Queue.concSeqSpec`, for all `ConcAny` kinds, all scripts, all `PChoice` schedules. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Row moved to `RegistryHeavy.lean`.

- `Proofs/Phase8/QueueFam3.lean`: root start as `FA0` chains (5 kinds), done-during-join and drain as `FD` chains, single join steps as `MStep` facts.
- `Proofs/Phase8/QueueConcCore.lean` (generic coupling, about 1200 lines): child interface `ChildI` (state value per contents, invariant `Ok`, child families with rank, drain steps); invariants `Run`/`Idle` over child state × root state × join protocol; the 8 `MultiFiber.Spec` obligations; `outcomes_of_child`.
- `Proofs/Phase8/QueueConcChild.lean`: `mkChildI` builds a `ChildI` from a dispatcher. Each op is a non-blocking chain with its `specOp` step, or a blocking chain cut at the two allocations.
- The blocked end states are not transparent (the step writes the child's own cont cell). The core treats them as a separate case (`BlkX`, `Run.cblk`).
- `Proofs/Phase8/QueueConcSpec.lean`: dispatchers for the abstract queue (free cap; unbounded = bounded `intMax`) and for `Synchronous` (state always empty).
- Real library: `spikes/queue-conc-seq` (9 kinds, 1555 scripts of length ≤ 4): FIFO 13995/13995, `TestControl` (2 seeds) 27990/27990, default runtime 13995/13995 on v3.7.1 and series/3.x `3.7.1-89-de84c01`.
- `QueueFam.jpB_F`, `jpC_F` marked superseded (review 30, N4).
- Still open: `std.Queue.Async.seqSpec` (own decoder equations, ring-buffer op chains, a `ChildI`; the core is reusable), `std.Queue.twinSeq`. Notes: [track Q6 notes](../../raw/project-decisions/2026-12-15-phase8-track-q6-notes.md). Lean findings: [kernel evaluation](../lean/kernel-evaluation.md#coupling-proof-track-q6-phase-8).

Review batch 31 ([review](../../review/2026-12-16-review-batch-31.md)): **FAITHFUL** (proven). The theorem type is exactly `concSeqSpec`; `QQ` is the conclusion of `SeqSpec` and `ruleK` agrees with `ruleOf`. A wrong `ChildI` cannot be built: its obligations are real `MStep`s over `qenv` from the real start state, and the end cases carry the spec equalities. `childA`/`childS` use the `QueueFam`/`QueueFam2` chains with `decQ_objId`/`decS_syncObjId`; the root chains run the real `rootIO k`. `BlkX` keeps fewer facts than the real suspended state (not the child's own cell); this is sound because the blocked child never runs again. CI run `49663838712` built `QueueConcSpec`, checked its axioms and replayed it. The registry note keeps old "Open." sentences (N3).

## Track Q7: `std.Queue.Async.seqSpec` proven (batch 8.12)

**Proven**: `QueueAsyncSpec.asyncSeqSpec_proven : Props.Phase7.Queue.asyncSeqSpec`, for all `AsyncAny` kinds (`bounded`, `dropping` with `1 < cap < asyncLimit`; `unbounded`), all scripts, all `PChoice` schedules. Axioms: `propext`, `Classical.choice`, `Quot.sound`. Row moved to `RegistryHeavy.lean`.

- Real library first: `spikes/queue-async-seq` (7 kinds, 1555 scripts of length ≤ 4): FIFO 10885/10885, `TestControl` (2 seeds) 21770/21770, default runtime 10885/10885 on v3.7.1 and series/3.x `3.7.1-89-de84c01`.
- The Q6 core is reused. Two changes: the child owns a list of Ref cells (`QueueFamL.cBL`; Async objects have 2 or 3 cells), and a third op form `Blk1D` (block after one allocation, the `IOCont` cell; no `Deferred`, no handle). Q6 still builds with the same theorem.
- `QueueDecA.lean` (light): decoder equations `DecA`/`DecU` for a free object id.
- `QueueAsyncFam.lean`: 15 non-blocking op chains, blocking `take` (bounded, unbounded) and `offer` (full bounded), drain, root start (3 steps).
- `QueueAsyncSpec.lean`: dispatchers `dispB` (bounded and dropping, rule `ruleB`), `dispU`, and the theorem. `ruleOf (.bounded cap) = .block cap` because `cap ≠ 0`.
- No ring-buffer invariant: the model buffer is a list under sequential consistency (decision 59). The proof covers the sequentially consistent subset of JVM runs (see [queue families model](../cats-effect/queue-families-model.md)).
- Still open: `std.Queue.twinSeq` (progress lemma, emitted-value lemma, unbounded pair). Notes: [track Q7 notes](../../raw/project-decisions/2026-12-16-phase8-track-q7-notes.md). Lean findings: [kernel evaluation](../lean/kernel-evaluation.md#async-queue-chains-track-q7-phase-8).

Review batch 32 ([review](../../review/2026-12-16-review-batch-32.md)): **FAITHFUL** (proven). The theorem type is exactly `asyncSeqSpec`; the props did not change. `AsyncAny` (`1 < cap < 65534`, `unbounded`) is not an extra assumption: it is the factory's routing to `BoundedAsyncQueue`/`DroppingAsyncQueue`/`UnboundedAsyncQueue` (`Queue.scala:74-91`, `:196-200`); cap 0 and 1 go to `synchronous` and `boundedForConcurrent` (covered by `concSeqSpec`). `Blk1D` (one cont cell, handles unchanged) matches `F.cont`/`F.async`/`F.asyncCheckAttempt` (`Queue.scala:635`, `:803`, `:907`), all one `IOCont` in `IO`. The sequential-consistency scope is stated honestly; for this harness it is small, because one fiber at a time uses the queue and the join orders memory. `concSeqSpec_proven` keeps its type. CI had not built the new modules at review time (C1).

## Track Q8: `std.Queue.twinSeq` false in the model; progress for every kind (batch 8.13)

**Result**: `std.Queue.twinSeq` is false in the model and stays `open` (not refuted, not provable).

- `QueueTwinSeq.twinSeq_false_model : ¬ twinSeq` (axioms `propext`, `Classical.choice`, `Quot.sound`). Input: cap 2, pair (`unboundedConc`, `unbounded`), script of `intMax + 1` offers. The Concurrent side (`block intMax`, `Queue.scala:101-103`) has a `blocked` run; every Async run (`UnboundedAsyncQueue`, `:105-106`) is `done`. The proof never evaluates `intMax` (spec lemmas by induction over `List.replicate`).
- No bug record: a reproducer needs about 2^31 queue cells (review 25 N2). So no refutation under the project rules.
- **Progress** (review 24 N3 gap closed): `concProgress` (`ConcAny`), `asyncProgress` (`AsyncAny`): every script has a halting harness run that meets `QQ`. Generic lemma `MultiFiberProg.exists_obs_of_prog` (ranked run and idle predicates, rank `Nat × Nat × Nat`, potential (rank, run bit), auto-yield keeps the rank only while `autoCedeIters ≤ 512`). Queue instance `QueueProg.exists_run_of_child`, ranked child positions in `QueueProgPos.lean`.
- Real library: `spikes/queue-twin-seq` (3 pairs, caps 2, 3, 4, 65533, 1555 scripts of length ≤ 4): FIFO, `TestControl` (3 seeds), default runtime 13995/13995 on v3.7.1 and series/3.x `3.7.1-89-de84c01`.
- Still missing for a variant on ordinary scripts: `o'.out = o.out` (seqSpec fixes only `events o.out`). Route: carry `H.out = enc es` in the Q6 core invariants. Notes: [track Q8 notes](../../raw/project-decisions/2026-12-16-phase8-track-q8-notes.md). Lean findings: [kernel evaluation](../lean/kernel-evaluation.md#ranked-progress-track-q8-phase-8).

Review batch 33 ([review](../../review/2026-12-16-review-batch-33.md)): **FAITHFUL** (statement); `open` is the correct status (`refuted` needs a reproducer, `proven` is impossible). `twinSeq_false_model` reads as sound; the difference is real (`Queue.scala:101-103` vs `:105-106`), reached through the public API only by `Queue.unbounded[F]` with a non-`Async` `F` (N2). The ranked progress lemma is sound: a running state at full counters must lower the rank on an auto-yield; the model yields when `autoCedeIters ≤ 512` (`Model/Step.lean:1134-1141`). N1: register a variant for scripts with at most `intMax` offers now (`AGENTS.md` section 6), open, for the next Q track.

## Track Q9: `std.Queue.twinSeq.ordinary` proven (batch 8.14)

**Result**: new heavy row `std.Queue.twinSeq.ordinary`, **proven** (`QueueTwinSeqOrdinary.twinSeqOrdinary_proven`; axioms `propext`, `Classical.choice`, `Quot.sound`). `std.Queue.twinSeq` stays `open`.

- Statement `twinSeqOrdinary`: `twinSeq` for scripts with at most `intMax` adds (`Op.adds`: `offer`, `tryOffer`). Other quantifiers unchanged (review 33 N1; `AGENTS.md` section 6).
- Bound: `BoundedQueue` adds only if `size < capacity` (`Queue.scala:405`, `:422`); the size before an add is at most the number of earlier adds. So `specRun (block intMax) = specRun unbounded` for at most `intMax` adds (`specRun_block_eq_unbounded`). `intMax + 1` adds refutes `twinSeq` in the model, so the bound is exact.
- Out lemma (Q8 gap): the Q6/Q7 bookkeeping now uses the strict reading `evs` (every trace value decoded; a non-event value gets tag 8, no spec event has it) in place of `events`. `evs_inj` gives trace equality; `events_of_evs` and `qq_seq` keep `concSeqSpec_proven` and `asyncSeqSpec_proven` unchanged. The change was a rename (`evs_cons_ev` has the shape of `events_cons_ev`), not the 40-lemma plan of Q8.
- Proof: every run of a side meets `QQ` (`concQQ`, `asyncQQ`); the other side has a halting run with `QQ` (`concProgress`, `asyncProgress`); equal specs; `same_of_qq`.
- Real library: `spikes/queue-twin-seq/QueueTwinSeqOrdinaryCheck.scala`, 41355 pairs (exhaustive length ≤ 4, 3000 random length 5..12, 40 scripts with up to 2000 ops): FIFO, `TestControl` (3 seeds), default runtime all agree on v3.7.1 and on series/3.x `3.7.1-89-de84c01`. A 200 ms timeout alone gave false differences under CPU load; a differing pair now runs again with 5 s.
- Notes: [track Q9 notes](../../raw/project-decisions/2026-12-16-phase8-track-q9-notes.md).
- Review batch 34 ([review](../../review/2026-12-16-review-batch-34.md)): **FAITHFUL** (proven). The only new hypothesis is exact (`Queue.scala:405`, `:422`; `intMax + 1` offers refute `twinSeq`). `evs` is a strict strengthening of the old bookkeeping; `concSeqSpec_proven` and `asyncSeqSpec_proven` keep their types. Note N1: the proof uses the bound only for the unbounded pair, so the bounded and dropping twins agree on every script in the model; no row says so.

## Track Q10: `std.Queue.twinSeq.finite` proven; ranking for the Q6–Q9 tools (batch 8.15)

**Result**: new heavy row `std.Queue.twinSeq.finite`, **proven** (`QueueTwinSeqFinite.twinSeqFinite_proven`; axioms `propext`, `Classical.choice`, `Quot.sound`). Closes review 34 N1.

- Statement `twinSeqFinite`: statement 6 for (`boundedForConcurrent(cap)`, `bounded(cap)`) and (`droppingForConcurrent(cap)`, `dropping(cap)`), every script, no bound on adds; all caps `2 ≤ cap < asyncLimit`, all schedules, both directions. Both sides refuse or drop an add at the same capacity, so only the unbounded pair needs the `intMax` bound.
- Proof: the first two cases of `twinSeqOrdinary_proven` (they never used the bound), in a new module `QueueTwinSeqFinite.lean`.
- Real library: `spikes/queue-twin-seq/QueueTwinSeqFiniteCheck.scala`, 55212 pairs (caps 2, 3, 4, 7, 100, 65533; also 6 scripts with about 100000 adds each): FIFO, `TestControl` (3 seeds), default runtime all agree on v3.7.1 and on series/3.x `3.7.1-89-de84c01` (`Queue.scala` unchanged up to series/3.x `afba151`).
- Ranking of the open rows for the Q6–Q9 tools (full table in the notes): (1) `std.Dequeue.queueTwin`, `std.Dequeue.seqSpec`: same one-child shape, but the core and the root chains are tied to the Queue harness closures (`QH`); the Dequeue harness (`DH`) needs its own chains, coupling instance and progress (estimate 3–5 tracks; best route: a core that is generic in the harness); (2) `std.PQueue.seqSpec` (plus a heap invariant); (3) the many-fiber Queue rows (k children, cancel plans); (4) `std.Dispatcher.futureHoldsResult`: not reachable (arbitrary user programs, n workers, `Supervisor`; needs a `SchedP` invariant); (5) Mutex, Semaphore, AtomicCell many-fiber rows (user code). No open row is in reach of one track; no row moved in task 2; no bug record.
- Notes: [track Q10 notes](../../raw/project-decisions/2026-12-16-phase8-track-q10-notes.md).
- Review batch 35 ([review](../../review/2026-12-16-review-batch-35.md)): **FAITHFUL** (proven). `twinSeqFinite` is `twinSeq` with `twinPairs` cut to its first two pairs, no new hypothesis; the proof cases are copies of `twinSeqOrdinary_proven` that never used `hs`. The ranking reasons are accurate (`DH` has `recON`, `QH` has `drainAgain`; `QueueFam3`, `QueueSegs` use `QH`). Note N5: no open row is in reach of one track with these tools; plan the harness-generic core as a multi-track job or pick a row outside the Queue tools.

## Track Q11: the one-child coupling core generic in the harness (batch 8.16)

**Result**: first track of the Dequeue job (review 35 N5). No row changed status; no bug record.

- The core `QueueConcCore.outcomes_of_child` is generic in a harness record `Harness` (`Proofs/Phase8/OneChildHarness.lean`): five closure terms `HN` (`joinNext`, `joinRec`, `cancelNext` continuations, drain, script), the environment, and 17 step facts of the fixed harness code (root join, root after the join, child end, woken root). The final spec is a value `Sp`; the end bookkeeping is `BKe Sp out q` (`BK r s out q []` by definition).
- Queue instance `QueueHI.qHI` (fields = the old `QueueFam3`/`QueueFamL`/`QueueFam2` lemmas). All Queue proofs build through it. The registered theorem statements and `Props/`, `Proofs/Phase7/` are not in the diff.
- Dequeue instance `DequeueHI.dHI`, all fields proved by symbolic runs in `henv natLe` (`dequeueProfile`, tactics `dfsym_step`, `dfsym_run`, `dmsym_eq`; decoder equation `dhenv_callV_lib` from the real `ofId?` functions). Root starts for `dq cap`, `dqU` and the twin queues `boundedConc cap`, `unboundedConc` in the Dequeue harness.
- Gotcha: `fsym_run` compares the target with `==`. Generic families mention `CM`, `cmm` and `HN` projections, so run `dsimp only [FD, CM, cmm]` (after unfolding the families and `dN`) first; `fsym_step` uses `isDefEq` and needs nothing.
- Plan (4–5 tracks): Q12 generic child builder and progress (`mkChildI`, `QueueProg` over `HI`); Q13 the Queue ops in the Dequeue harness (decoder facts in `henv natLe`, op chains with the `DH` closures); Q14 the Dequeue ops (free dequeue object id, `BankersQueue` codec, `QueueOp` subset first, then all DOps); Q15 the `dqSpecRun` bridge, progress, `dqQueueTwin`, then `dqSeqSpec`.
- Notes: [track Q11 notes](../../raw/project-decisions/2026-12-16-phase8-track-q11-notes.md).
- Review batch 36 ([review](../../review/2026-12-16-review-batch-36.md)): the five Queue rows stay **FAITHFUL**. The statement lines of the registered theorems, `Props/`, `Proofs/Phase7/`, `Model/` and `Std/` are not in the diff. `Harness` has 17 `Prop` fields and no defaults: `qHI` fills them with unchanged Q3–Q7 lemmas, `dHI` with `d_*` theorems; `dhenv_callV_lib` is an equation about the real decoder. Notes: `queueTwin` first gives little evidence with one fiber (N2); the heavy CI audit already ran out of time, so budget CI before Q12 adds modules (N3).

## Limits

- The fixed-run method needs one closed run. The track P2/P3 method covers scripts of any length over all schedules, but only for one fiber (user code as a behaviour table is fine, track P3).
- Update (tracks Q6, Q7): the Concurrent and the Async side are proven (`concSeqSpec_proven`, `asyncSeqSpec_proven`); the history below is kept. Dequeue, PQueue `seqSpec` stay open.
- The queue-family `seqSpec` harnesses run the script in a child fiber that the root starts and joins (`runs k [s] [] (.join [0])`). Two fibers are live, so the single-fiber lemma does not apply. Missing: a two-fiber schedule lemma for start-then-join; then per family the ScalaQueue state invariant (Concurrent), the ring-buffer invariant (Async), the BankersQueue lemma (Dequeue), the binomial-heap invariant for an order total only on the offered elements (PQueue). `std.Queue.twinSeq` needs both sides' `seqSpec` or a simulation. Correction (review batch 24, N3): the `seqSpec` of both sides is not enough. `SameResults` is `∀ o … → ∃ o' …` over `outcomesP` (`∃ fuel cs`), so each side also needs a halting run for every script (a progress lemma, as review 23 N1). Track P4 (batch 8.5) proved the generic lemma (`MultiFiber.outcomes_of_spec`). Still missing: the `Spec` instance for start-then-join. It needs predicates for the product of the root's join-protocol states and the child's script families, a frame for the shared heap fields (`conts`, `handles`, `trace`, `ready`; the child's blocking paths allocate conts and handles), the join callback of the child's `done` (cont `initial` → result; `waiting` → wake), and `sym_run` support for two-fiber states (`MStep`). A tiny program (child `pure 7`, root joins) has 247 reachable states over all `PChoice` lists, all `done (succeeded (ocSucceeded 7))`.
- Update (track Q8): settled in the model (`twinSeq_false_model`), row open; see the track Q8 section. `std.Queue.twinSeq`, unbounded pair: `ruleOf` gives `block intMax` to `unboundedForConcurrent`. A script with 2^31 - 1 offers or more blocks on the Concurrent side in the model and not on the Async side. Not a bug record: a refutation needs the progress lemma, and a Scala reproducer needs about 2^31 elements. Review batch 25 (N2): the difference is also in the Scala code (`Queue.scala:101-103` `boundedForConcurrent(Int.MaxValue)` vs `:105-106` `UnboundedAsyncQueue`; public `unbounded` picks by instance, `:160-167`) and contradicts the Scaladoc of `unbounded` ("offer never blocks semantically", `:151-153`). So `twinSeq` is probably false in the model for this pair. Candidate note (likelihood very low, maybe intended). Settle it by a refutation for the pair (needs the progress lemma) and a variant for scripts with fewer than `intMax` offers; do not weaken the row.
- Review batch 22: FAITHFUL (proven). The schedule `[]` encodes the documented precondition (the partner already waits); the row is one scenario (FIFO schedule, one partner, no cancel), as review batch 14 N1. Wrong functions (`tryTake` drops, `tryOffer` always `false`, `tryOffer` drops) break it (batch 14, kernel); a deadlock is a result and breaks it too; only a queue that never stops satisfies the "run that stops" form.
- The generated files are large (0.8 MB and 1.0 MB). Regenerate them with the two scripts; the output is byte-identical.

Review batch 29 ([review](../../review/2026-12-15-review-batch-29.md)): the family-chain lemmas state what the track claims (`TrC`: child owns `refs`, `out`, `deferreds`; `TrR`: two-entry table, root owns no heap field; cuts at allocations with `c`/`hd` free). Fixed parts: `childF` shape, one state cell, two-entry table. `regR` (`outcome := none`) is sound under the precondition `w.c.outcome = none`. The coupling invariant must keep each chain precondition across preemptions: the other fiber never writes cell `c` (`HasCell c`); a child that finishes during `jp3 → jp5` goes to the done-during-join paths (N7). Review 28 N4, N5 closed. Queue rows keep their verdicts.

## See Also

- [Phase 8 search (track E)](phase8-search.md)
- [Project plan](project-plan.md)
- [Queue families model](../cats-effect/queue-families-model.md)
- [Kernel evaluation](../lean/kernel-evaluation.md)
- [Certificate checks](../lean/certificate-checker.md)
- [Registry and audit](registry-and-audit.md)
- [Review batch 22](../../review/2026-12-14-review-batch-22.md)
- [Review batch 23](../../review/2026-12-14-review-batch-23.md): both track P2 rows FAITHFUL (proven; one fiber, no user code); the `SeqEnv` decoder copies have equality proofs (`BP.callP_eq`, `MP.callP_eq`, `go_succP`, `go_libP`), so they are not a second model
- [Supervisor model](../cats-effect/supervisor-model.md) (track P4: variant 13)
- [Raw notes of track Q2](../../raw/project-decisions/2026-12-15-phase8-track-q2-notes.md)
- [Raw notes of track Q3](../../raw/project-decisions/2026-12-15-phase8-track-q3-notes.md)
- [Raw notes of track Q6](../../raw/project-decisions/2026-12-15-phase8-track-q6-notes.md)
- [Raw notes of track Q7](../../raw/project-decisions/2026-12-16-phase8-track-q7-notes.md)
- [Raw notes of track Q9](../../raw/project-decisions/2026-12-16-phase8-track-q9-notes.md)
- [Raw notes of track Q11](../../raw/project-decisions/2026-12-16-phase8-track-q11-notes.md)
- [Raw notes of track Q4](../../raw/project-decisions/2026-12-15-phase8-track-q4-notes.md)
- [Review batch 24](../../review/2026-12-15-review-batch-24.md): `std.AtomicCell.seqSpec` FAITHFUL (proven; one fiber, user code = behaviour table); segment hypotheses come from the split of `stepSpec`; the `twinSeq` plan needs a halting run per side (N3)
