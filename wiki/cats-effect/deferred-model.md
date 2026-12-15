# Deferred model (complete once, no lost wake-up)

> Sources: Cats Effect source at v3.7.1 (`core/shared/src/main/scala/cats/effect/IODeferred.scala:21-80`, `IO.scala:1824`, `kernel/shared/src/main/scala/cats/effect/kernel/Deferred.scala:29-48`, `:90-190`, `:243-254`); own Lean work and scala-cli runs, 2026-12-15
> Raw: [Review batch 28 notes](../../raw/project-decisions/2026-12-15-review-batch-28-notes.md), [Phase 8 track N3 notes](../../raw/project-decisions/2026-12-15-phase8-track-n3-notes.md)

## Overview

`IO.deferred` is `IODeferred` (`IO.scala:1824`). The run-loop mirror has it since Phase 2 as runtime closures (`RtFn.deferredDefer` … `deferredComplete`, `Model/Step.lean`) over `Heap.deferreds`; the difftest ops `deferredNew`, `deferredGet`, `deferredComplete` cover it (`difftest/cases/deferred.jsonl` kills the two-waiters mutant, [Differential testing](../methodology/differential-testing.md)). Phase 8 batch 8.8, track N3 (candidate D1) adds the first property of `Deferred`.

## Files

| File | Content |
|---|---|
| `CatsEffectInLean/Props/Phase8/DeferredOnce.lean` | harness (namespace 153), `deferredCompleteOnceWakesAll` |
| `CatsEffectInLean/Proofs/Phase8/DeferredOnce.lean` | witness `deferredOnce_satisfiable`, wrong functions `getNever`, `completeTrue`, `getZero` (kernel) |
| `tools/DeferredSmoke/Main.lean` | `lake exe dsmoke [runs] [base]` |
| `spikes/deferred-once/Smoke.scala` | real library: `IODeferred` and the `AsyncDeferred` twin, TestControl and the default runtime |

## Statement `core.IODeferred.completeOnceWakesAll` (open)

- Source (c): the class Scaladoc (`Deferred.scala:33-41`: "completed exactly once", "`complete(a)` on an empty `Deferred` will set it to `a`, notify any and all readers currently blocked on a call to `get`, and return true", "already been completed … return false") and `DeferredSink#complete` (`:246-249`).
- Harness: one `Deferred`; a script of `getter c` and `completer v` actions, each in a started fiber; the root cancels the getters with `c = true` after all starts, then joins all fibers in script order. No user code: the values are data (as the queue harnesses).
- Claim (every script with a completer, every `DEnv` environment, all fuel and `pick` lists): the root ends `Succeeded(())` (no lost wake-up), exactly one `complete` returns true, every `get` returns the winner's value.
- Wrong functions (kernel, `DEnv'` holds for each): a `get` that never returns (blocked), a `complete` that always returns true (two winners), a `get` that returns `0` (no winner with that value).
- Smoke and real-library counts: the track N3 note.

## Twins

- `AsyncDeferred` (`Deferred.scala:90-190`, a `Ref` of a state with a `LongMap` of readers): used by `Deferred.unsafe[F: Async]`, `Deferred.in` and by `Deferred[F]` for an `F` whose `deferred` is the kernel default. No Lean mirror. The real-library smoke runs the same harness on both implementations.
- Wake order: `IODeferred` calls the callback stack newest first; `AsyncDeferred` calls the readers in id order. No order is promised, and the claim does not depend on it.

## Review

Review batch 28 ([review](../../review/2026-12-15-review-batch-28.md)): `core.IODeferred.completeOnceWakesAll` FAITHFUL (statement; open). The `get`/`complete` mirror is the reviewed `IODeferred` runtime mirror (`IO.deferredGetOf` = `cell.get()` at call time, `IODeferred.scala:71`); `HasCompleter` is a documented precondition (`get` on an empty `Deferred` blocks); cancel of a waiting getter is in the schedule space; kernel wrong functions pass. Citation slip: the class-doc sentences are at `Deferred.scala:33-41`, not `:32-40`.

## Gotchas

- A harness `flatMap` function must return a program (`UserOut.prog`); `UserOut.ret` there is `Abort.illTyped` (`Step.tryUser2`). Thunks of `delay` return values.
- A wrong `get` that never returns can be built without extra library closures: join the root fiber (the root waits for the getter in its join, so the run is `blocked`).

## See Also

- [IO ADT and fiber state](io-adt-and-fiber-state.md)
- [Scheduler model (multi-fiber, replay)](scheduler-model.md)
- [memoize model](memoize-model.md) (uses `Deferred`)
- [Phase 8 search](../methodology/phase8-search.md) (track N3)
