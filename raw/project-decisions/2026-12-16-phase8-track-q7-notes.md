# Phase 8 track Q7 notes (2026-12-16): `std.Queue.Async.seqSpec` proven

Source: own work (implementation agent, batch 8.12, decision 95).

## Result

`CatsEffectInLean.Proofs.Phase8.QueueAsyncSpec.asyncSeqSpec_proven : Props.Phase7.Queue.asyncSeqSpec`.
All `AsyncAny` kinds (`bounded cap` and `dropping cap` with `1 < cap < asyncLimit`, `unbounded`),
all scripts, all `PChoice` schedules and fuel. No hypothesis beyond `AsyncAny`.
The row moved from `Registry.lean` to `RegistryHeavy.lean`.

## Real-library smoke (before the proof)

`spikes/queue-async-seq/QueueAsyncSeqCheck.scala` (copy of `spikes/queue-conc-seq` for the Async
kinds): bounded 2, 3, 4, 65533; dropping 2, 3; unbounded. The runtime classes are
`BoundedAsyncQueue`, `DroppingAsyncQueue`, `UnboundedAsyncQueue`. All 1555 scripts of length ≤ 4
over offer/tryOffer/take/tryTake/size/cede: FIFO 10885/10885, `TestControl` (2 seeds)
21770/21770, default runtime 10885/10885, `CHECK OK asyncSeqSpec`. Same on v3.7.1 and on
series/3.x `3.7.1-89-de84c01`.

## Modules

| Module | Heavy | Content |
|---|---|---|
| `QueueFamL` | yes | `cBL o rs s`: child state with a list of Ref cells (was one cell); `cedeL`, end steps, `drL`, `jStartL`, `childNew_resume_L` |
| `QueueConcCore` | yes | changed: `ChildI.sv : List Val → List Val` (cells per contents) |
| `QueueConcChild` | yes | changed: new op form `Blk1D` (one allocation, then a chain to the suspended state); `Disp` has three cases |
| `QueueConcSpec` | yes | changed only in form (`svA q = [stQ q q.length]`); the theorem is the same |
| `QueueDecA` | no | decoder equations `DecA`, `DecU`; `decA_bObjId`, `decU_uObjId` |
| `QueueAsyncFam` | yes | 15 non-blocking op chains, 3 blocking pairs (`bTake`, `uTake`, `bOffer`), drain, root start |
| `QueueAsyncSpec` | yes | dispatchers `dispB` (bounded and dropping), `dispU`; `childB`, `childU`; the theorem |

## Findings

- The Async model is a list under sequential consistency (decision 59), so no ring-buffer
  invariant was necessary. The old registry note asked for one; that sentence is superseded.
- The Async objects have 3 cells (buffer, takers, offerers) or 2 (unbounded). The Q6 core
  assumed one cell. Changing `sv` to a list was a local change: Q6 still builds.
- Blocking in the Async queues allocates one `IOCont` cell only (no `Deferred`, no handle). The
  Concurrent `BlkD` has three chains; `Blk1D` has two.
- A comparison in the run that depends on a free list (`decide ((bufOf v 0).length < cap)`)
  does not reduce. Fix: keep the buffer value free (`bv`) with `hb : unlistV bv = some q`, and
  give the comparison as a hypothesis in the exact form that the run produces:
  `((unlistV bv).getD []).length < cap`. The tactic matches a hypothesis by `isDefEq`.
- `fsym_run_q n` with a metavariable target needs the exact step count. "step k does not
  continue" means: use `n = k`. "family k not transparent" with `n > k` can also mean that the
  count is too high: the root start of the Async kinds needs 3 steps (Concurrent: 4).
- The end state has `listV (q ++ [x])` in kernel form (`List.rec …`). `rfl` and
  `with_unfolding_all rfl` fail. Fix: `simp` with the definitions, then induction on `q` with
  `congrArg (Val.pair a') ih`. Macro `fam_e` (needs `set_option hygiene false in`).
- The drain step `dr_some` needs 1 step (40 ran into the next iteration).
