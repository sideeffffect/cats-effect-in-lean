# IOLocal model and CE-0144

> Sources: Cats Effect source at v3.7.1 (`core/shared/src/main/scala/cats/effect/IOLocal.scala:143-341`, `IOFiber.scala:1058-1063`, `IO.scala:2318-2321`, `core/jvm-native/src/main/scala/cats/effect/unsafe/WorkerThread.scala:376-378`, `kernel/jvm-native/src/main/scala/cats/effect/kernel/SyncRef.scala:65-95`); own Lean work, difftest runs and scala-cli runs, 2026-12-15
> Raw: [Review batch 36 notes](../../raw/project-decisions/2026-12-16-review-batch-36-notes.md), [Track N11 notes](../../raw/project-decisions/2026-12-16-phase8-track-n11-notes.md), [Review batch 29 notes](../../raw/project-decisions/2026-12-15-review-batch-29-notes.md), [Phase 8 track N4 notes](../../raw/project-decisions/2026-12-15-phase8-track-n4-notes.md)

## Overview

Phase 8 batch 8.9, track N4. `IOLocal` is fiber-local state. Each operation is one `IO.Local(f)` (tag 22): the run loop applies `f` to the fiber's `IOLocalState` (an immutable `Map[IOLocal[?], Any]`) and gets `(newState, result)`. A started fiber gets a copy of the parent's state; `join` does not copy it back.

The `Local` case of the run loop has **no** `try` (`IOFiber.scala:1061`). Every other user-code call in the run loop has one. `update(g)`, `modify(g)` and every lens operation call user code inside `f`. So an exception of that user code leaves the run loop (CE-0144).

## Files

| File | Content |
|---|---|
| `CatsEffectInLean/Model/IOLocal.lean` | mirror: closures `LL` (namespace 154), `IOLocalState` ops (`lookup`, `getOrDefault`, `remove`, `updated`), `call`, `applyIO`, `opIO` |
| `CatsEffectInLean/Props/Phase8/IOLocalThrow.lean` | `ErrorValueWith`, `updateErrorValue`, `modifyErrorValue` |
| `CatsEffectInLean/Proofs/Phase8/IOLocalThrow.lean` | refutations, fixed twin `fixedOp`, wrong functions |
| `bugs/CE-0144.yaml`, `reproducers/CE-0144/Repro.scala` | bug record and reproducer |
| difftest | ops `localNew`, `localGet`, `localSet`, `localReset`, `localUpdate`, `localModify`, `localGetAndSet`, `localGetAndReset`; generator `tpl_local` (`p_local`) |

## Encoding

- The `IOLocal` object is `Val.fn (LL.obj r d).id` (decision 58). `r` is its identity (`new IOLocalImpl` is a new object; the `Map` key is the object). The `apply` thunk allocates an unused `Ref` cell to get a fresh number.
- The state is a list `.pair (.pair (.ref r) v) rest`; a new fiber starts with `.unit` (the empty map). The entry order is not observable.
- The `Local` function of `update`/`modify` calls the user function through the dispatcher, so it can raise and emit.
- Not mirrored: `lens`, `asLocal`, thread-local propagation (`IOLocalPlatform`, off by default).

## Difftest

- Scala runner (`Interp.scala`, `Runner.scala`): the harness records an exception that leaves the run loop (`noteEscape`); the replay stops with outcome `{"t":"uncaught"}` after that step. The Lean side prints the same for `Summary.uncaught` (`Replay.lean`).
- The model stops the whole run at an uncaught exception; the real runtime drops only that fiber (other fibers go on). The runner stops at the first escape, so both sides agree; the difference is not compared.
- Agreement (`opcount.py --seeds 161 162 163 --n 20000 --boost tpl_local=33`): 60,000 of 60,000 cases agree; 52,391 cases use `localNew` and `localGet` (each seed above 17,400), `localUpdate` 31,578, `localModify` 26,542, `localSet` 24,151, `localGetAndSet` 20,013, `localReset` 17,129, `localGetAndReset` 17,100. Fixed cases `cases/iolocal.jsonl` (29; testcontrol copies are unsupported in Lean).

## CE-0144 (refuted)

- Statement (`core.IOLocal.update.errorValue`, `core.IOLocal.modify.errorValue`): root `IOLocal(d).flatMap(l => l.update(f))`; a pure `f` that returns gives `Succeeded(())` (`modify`: the output); a pure `f` that throws a non-fatal `e` gives `Errored(e)`. Sources: the twin `Ref#update` (`SyncRef.scala:65-72`, `F.delay`), and the run-loop invariant (user-code exceptions become `Errored`).
- Refutation: `d = 3`, `f` throws `UserError(5)`: the run stops `uncaught` (kernel).
- Fixed twin: `update(f) = get.map(f).flatMap(set)` (exact, because the state is fiber-local): `Errored`. Wrong functions (always error, never call `f`, always fatal, always cancel): each refuted.
- Real library (`scripts/run_reproducers.sh CE-0144`, v3.7.1 and series/3.x): `attempt`, `guarantee` (finalizer never runs), `timeout(1s)` and a lens getter all hang; twins `Ref#update` and `get.flatMap(set(f(_)))` give `Left(Boom)`. `WorkerThread` reports the exception and drops the fiber.
- Track N11 probe L1: `IOLocal#asLocal` (since 3.6.0) and `asLocal[F]` (new in 3.7.0; both at `IOLocal.scala:247-269` at v3.7.1) build `local(fa)(f)` with `self.modify(e => f(e) -> e)`, so a throwing `f` hangs too (TestControl non-termination). Added to `bugs/CE-0144.yaml`; not a new record. Correction (review batch 36 N6): `asLocal` exists since 3.6.0 (`IOLocal.scala:243` at v3.6.0); only `asLocal[F]` is new in 3.7.0. Track N12 fixed the record line (`bugs/CE-0144.yaml` `functions`).
- `maybe_intended`: possibly. `IOLocalLens` says "our getters and setters are pure" (`IOLocal.scala:333`); the Scaladoc of `update`/`modify` says nothing about exceptions.

## Gotchas

- An exception that leaves a run loop on the real runtime is not an outcome: the fiber is gone, so `join`, `timeout` and `cancel` wait forever. A reproducer must use a timeout outside `IO` (`Await.result` on `unsafeToFuture`) and `sys.exit`.
- A kernel proof about the concrete id `(LL.obj r d).id` can time out (the kernel unfolds the closure codec); state the lemma for a variable id (`objOf_of`).
- The worker thread prints the escaped exception on stderr; silence it in the reproducer.

## Review

- Review batch 29 ([review](../../review/2026-12-15-review-batch-29.md)): `core.IOLocal.update.errorValue` and `core.IOLocal.modify.errorValue` **FAITHFUL** (refuted, CE-0144). Citations correct at v3.7.1, except the bug record: `IOLocalLens` is at `IOLocal.scala:315-343`, not `:312-341` (N1). Difftest ops and the `uncaught` outcome are faithful for the run up to the first escape.
- Limit (N4): the model stops the whole run at an uncaught exception; the real runtime drops only that fiber (`WorkerThread.scala:376-379`). A later property about other fibers after an escape needs a model of the dropped fiber first.
- Namespace 154 is shared: `LL` uses tags 0–8, the proof-only `FK` closures tags 20–22 (no collision; N5).

## See Also

- [Run-loop model](runloop-model.md)
- [Semantics of CE3](semantics.md)
- [Phase 8 search](../methodology/phase8-search.md)
- [Differential testing](../methodology/differential-testing.md)
- [Difftest program format](../methodology/difftest-program-format.md)
- [Resource use model, CE-0145](resource-use-both-model.md) (track N5 audit of the other user-code calls)
