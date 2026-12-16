# Phase 8 track N5: audit of user-code calls without a guard (CE-0144 follow-up)

Date: 2026-12-15. Source: Cats Effect v3.7.1 (`~/Projects/cats-effect`, tag `v3.7.1`), read by
the track N5 agent. Paths are relative to the repository root. "Guarded" = the call is inside
`try ... catch { case t if UnsafeNonFatal(t) => ... }` (or inside a lambda that the run loop
calls inside such a `try`), so a non-fatal throw becomes an `IO` error.

## IOFiber.runLoop (`core/shared/src/main/scala/cats/effect/IOFiber.scala`)

| Case | Site | User code | Guard |
|---|---|---|---|
| 0 Pure, 1 Error | `:259-269` | none | — |
| 2 Delay | `:280` `cur.thunk()` | thunk | guarded `:281-286` |
| 3 RealTime, 4 Monotonic, 5 ReadEC | `:295-311` | none (runtime clock: runtime configuration, not program code) | — |
| 6 Map | `:325` `f(v)`; inlined Delay `:359` `f(delay.thunk())` | map function, thunk | guarded `:326-331`, `:360-366` |
| 7 FlatMap | `:399` `f(v)`; inlined Delay `:429` | flatMap function, thunk | guarded `:400-405`, `:430-436` |
| 8 Attempt | inlined Delay `:487` | thunk | guarded `:488-494` |
| 9 HandleErrorWith | `:526` push `cur.f`; called in `failed` `:1309` | handler | guarded `:1310-1315` |
| 10 Canceled | `:532-540` | none | — |
| 11 OnCancel | `:545` push `EvalOn(cur.fin, ...)` | finalizer is an `IO` value | — |
| 12 Uncancelable | `:570` `cur.body(poll)` | body | guarded `:571-576` |
| 13 UnmaskRunLoop | `:585-602` | none | — |
| 14 IOCont | `:760` `body[IO].apply(cb, get, FunctionK.id)` (the `k` of `IO.async` runs here) | async registration | guarded `:759-767` |
| 15 IOCont.Get | `:771-883` | none (state machine) | — |
| 16 Cede | `:886-888` | none | — |
| 17 Start | `:890-906` | none | — |
| 18 RacePair | `:908-952` | library `IO.async` + `IO { ... }` | guarded (Delay) |
| 19 Sleep | `:954-981` | none (scheduler) | — |
| 20 EvalOn | `:983-1003` → `scheduleOnForeignEC(ec, this)` `:1366-1375` → `ec.execute(fiber)` | the user's `ExecutionContext` | **only `RejectedExecutionException` is caught** (swallowed: the fiber is dropped, comment "we're being externally murdered") |
| 21 Blocking | `:1022-1028`, `:1040-1046`; fallback `blockingR` `:1429-1435`; `interruptibleImpl` (`core/jvm-native/.../IOFiberPlatform.scala:60-70`) | thunk | guarded |
| 22 Local | `:1061` `cur.f(localState)` | `IOLocal` update/modify/lens functions | **not guarded: CE-0144** (already filed) |
| 23 Trace, 24 ReadRT | `:1065-1071` | none | — |

Continuations: `mapK` `:1218` guarded (`:1219-1224`), `flatMapK` `:1237` guarded (`:1238-1243`),
`handleErrorWithK` `:1309` guarded. `cancelationLoopFailureK` `:1487-1490` calls
`currentCtx.reportFailure(t)`; `done` `:1092-1126` calls `callbacks(oc)` (`:1100`) and
`currentCtx.reportFailure(e)` (`:1102`). The callbacks are internal (join listeners, the race
callback of `RacePair`) or the user callback of `IO#unsafeRunAsync` (unsafe API; a throw there
happens after the outcome is set). `reportFailure` of a user `ExecutionContext` is runtime
configuration. Not guarded, not filed (exotic inputs; see X1).

## SyncIO.runLoop (`core/shared/src/main/scala/cats/effect/SyncIO.scala`)

Suspend `:246` guarded (`:247-249`); `mapK` `:352`, `flatMapK` `:369`, `handleErrorWithK` `:378`
guarded. No `Local` case. All guarded.

## Data structures and std

| Site | User code | Guard |
|---|---|---|
| `Ref` from `IO.ref` = `SyncRef` (`kernel/jvm-native/.../SyncRef.scala:65-95`) | `update`/`modify`/`tryModify` functions | inside `F.delay`: guarded |
| `Ref.lens` = `LensRef` (`kernel/shared/.../Ref.scala:409-461`) | getter, setter | `get` = `F.map` (guarded); the rest through `underlying.modify` (guarded) |
| `MapRef.ofConcurrentHashMap` (`std/shared/.../MapRef.scala:168-224`) | functions | inside `delay`: guarded; the other `MapRef` factories go through `Ref` |
| `Deferred` | none | — |
| `IOLocal` (`core/shared/.../IOLocal.scala:152-209`, lens `:315-343`) | functions | run inside `IO.Local`: CE-0144 (same site, case 22) |
| `Supervisor` restart (`std/shared/.../Supervisor.scala:209` `restart(oc)`) | `checkRestart` | inside `flatMap` (guarded), but a throw skips `newCurrent.complete(null)` and `resultR.complete(oc)` (`:215-218`), so `join`/`cancel` of that fiber would hang. **Not reachable through the public API**: `apply(await, checkRestart)` is `private[std]` (`:131-134`); the only caller, `Dispatcher` (`std/shared/.../Dispatcher.scala:254`), passes the constant `always`. Not filed. |
| `Dispatcher` | only `F[A]` values (run in fibers) | — |
| `Resource#fold` (`use`, `both`; `kernel/shared/.../Resource.scala:156-196`) | `flatMap` functions | after an `Allocate`: inside the `use` function of `F.bracketFull` (`:173-183`): guarded, the release runs. A leading `Pure` chain (`:186-191`) runs `head(v)` while `use` builds the program (no resource is pending; X2) |
| `Resource#allocatedCase` (`:464-531`) | `flatMap` functions | after an `Allocate`: `continue(head(b), ...)` is a strict argument (`:507`), evaluated before `.onCancel`/`.onError` (`:508-510`): the throw is an error, but the release never runs. **CE-0145** (new). A leading `Pure` chain (`:518-523`) at build time: X2 |
| `IO#guaranteeCase` (`core/shared/.../IO.scala:523-530`) | finalizer function | `finalizer(Outcome.canceled)` is built at once (`:525`) inside the `Uncancelable` body (guarded): X3 |
| `IO.bracketFull` (`IO.scala:1826-1830`) | release function | `release(a, _)` goes to `guaranteeCase` after the acquire, so `release(a, Canceled)` is built at once: X3 |
| `WorkerThread.run` (`core/jvm-native/.../WorkerThread.scala:376-378`) | — | the sink: `catch { case t if UnsafeNonFatal(t) => pool.reportFailure(t) }`, the fiber is dropped |

## Candidates from the audit

| # | Site | Decision |
|---|---|---|
| CE-0144 | `IOFiber.scala:1061` (`Local`) | already filed (track N4); no new record for the same site |
| CE-0145 | `Resource.scala:507-510` (and `:522-523` in the same lambda) | **new bug**: different site (kernel `Resource`, not the run loop) and different root cause (strict evaluation of a user function before the error handler exists; the run loop does catch the throw). Refuted in Lean, reproduced on v3.7.1 and series/3.x. Removed as a side effect on series/3.7.x by PR #4630 (not on series/3.x). |
| X1 | `IOFiber.scala:1366-1375` (`evalOn` / `startOn` / blocking fallback with a user `ExecutionContext`) | not filed: needs an `ExecutionContext#execute` that throws something other than `RejectedExecutionException` (exotic); the drop on `RejectedExecutionException` is deliberate (comment at `:1370-1373`) |
| X2 | `Resource.scala:186-191`, `:518-523` with no earlier `Allocate` (`Resource.pure(a).flatMap(f).use(g)`) | not filed: `f` runs when `use`/`allocatedCase` is called, so a throw escapes the call before any `F` exists; no resource is pending, and inside an `IO` program the enclosing `flatMap` catches it. Low value (laziness, not safety) |
| X3 | `IO.scala:525`, `IO.scala:1829`, kernel `MonadCancel.scala:367` | not filed: a finalizer/release function that throws for `Canceled` makes every `guaranteeCase`/`bracketCase` fail (and `bracketCase` then never releases); but the failure is deterministic (every call fails), so tests find it at once, and IO and the kernel default agree (no twin divergence) |

## See also

- `wiki/cats-effect/iolocal-model.md` (CE-0144)
- `wiki/cats-effect/resource-use-both-model.md` (CE-0145)
- `bugs/CE-0145.yaml`
