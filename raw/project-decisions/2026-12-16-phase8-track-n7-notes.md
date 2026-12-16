# Phase 8 batch 8.12, track N7: IO finalizer and user-callback robustness, Dispatcher edge cases (2026-12-16)

Source: own findings of the track N7 agent (decision 95). Branch `feat/io-finalizer-callback-n7`.

## Scope

1. IO-level twins of CE-0145/CE-0146: a finalizer or release that throws (in the user function) or
   raises (in the returned `IO`) in `IO#guaranteeCase`, `bracketCase`, `onCancel`, `onError`.
2. User-callback robustness: `async`/`async_` callback twice, after cancel, inside the
   registration; `IO.fromFuture`, `IO.cont`.
3. `IO.timeout`/`timeoutTo`, `raceOutcome`, `Dispatcher`/`Supervisor` edge cases.

## Probe (real library, v3.7.1, `spikes/n7-probe/Probe.scala`, scala-cli, TestControl where time matters)

| # | Program | Result |
|---|---|---|
| F1 | `raiseError(E1).guaranteeCase { case Errored(_) => throw E2 }` | `Left(E2)`; E1 lost; nothing reported |
| F2 | same, finalizer returns `raiseError(E2)` | `Left(E1)`; E2 reported (`reportError`) |
| F2k | F1 through `MonadCancel[IO]` (kernel default) | same as F1 |
| F3 | nested `guaranteeCase`, inner finalizer throws E3 | outer sees `Errored(E3)` |
| F4 | `onCancel` chain a, raise E4, c; canceled | `Canceled`, finalizers `[a, c]`, E4 reported |
| F5 | `bracketCase`, release raises on `Canceled` | `Canceled`, `[rel, outer]`, E5 reported |
| F6 | `onError` partial function throws E6 | `Left(E6)` |
| F7 | `bracketCase`, release throws E7 on `Errored` | `Left(E7)`; outer sees `Errored(E7)`; not reported |
| A1-A12 | `async`/`async_`/`cont`/`fromFuture` edge cases: callback twice (first wins), callback in registration then raise (`Errored`), `null` result (`NullPointerException`), callback after cancel (ignored, finalizer once), `get` in a finalizer, `get` twice, `fromFutureCancelable` cancel runs its finalizer | all as documented |
| T0 | `uncancelable(canceled.as(1))` | `Succeeded(1)` |
| T1-T4 | `timeout`, `timeoutTo`, `timeoutAndForget` of a masked self-cancel; `pure(0).guarantee(canceled.timeout(1 s))` | hang (`None` after the deadline) |
| T5 | `canceled.raceOutcome(canceled)` | `Right(Canceled)` |
| T6, T7 | `race` with a self-canceling side (rule 8), `parTraverseN` with a masked self-cancel | hang (documented: `poll(canceled) *> never`) |
| D0 | `IO#unsafeToFutureCancelable(never)`, cancel | result `Failure(CancellationException)` |
| D1-D3 | `Dispatcher.parallel`: cancel a running effect (`await` false and true), self-cancel | cancel `()`, result Future **pending** |
| D4 | cancel after completion | result success |
| D1s, D2s | `Dispatcher.sequential`: cancel of a running effect | ignored (`Executor.inplace` has no cancel; issue #4069, #3898) |

## Decisions

- **CE-0147** (filed): `Dispatcher#unsafeToFutureCancelable` never completes the result Future of
  a canceled effect. Twin `IO#unsafeToFutureCancelable` fails it with `CancellationException`
  (`IO.scala:1092-1102`). `promisory` (`Dispatcher.scala:300-321`) completes the promise only in
  `redeemWith` (`:317-319`). Priority low, kind liveness.
- **F1/F7 (not filed)**: a finalizer that throws for `Errored` replaces the error and is not
  reported; a finalizer that raises is reported and the first error stays. Reasons: no leak (the
  throwing finalizer has no effect to lose); the documented equivalence
  `io.guaranteeCase(f) <-> IO.unit.bracketCase(_ => io)((_, e) => f(e))` (IO.scala Scaladoc)
  holds (F1 and F7 agree); the kernel default agrees (F2k); the result is the same as a Java
  `finally` that throws. Same class as track N5 A4 (eager throw, not filed) and track N "N3".
- **T1-T4 (not filed, duplicate)**: `timeout` of a masked self-cancel waits for the deadline or
  hangs. Upstream issue #3396 (closed 2023-02-25, "Timeout on a canceled IO") shows exactly this
  and discusses a "biased race"; issue #3456 (open) proposes an inclusive `race`. Deliberate
  idiom (`race` rule 8, `GenSpawn#cancelable` Scaladoc).
- A1-A12, T0, T5, D4: no defect.

## Duplicate searches (gh, read only, 2026-12-16)

- Issues, 0 results: "Dispatcher future never completes cancel", "unsafeToFutureCancelable never
  completes", "Dispatcher CancellationException", "Dispatcher cancel Future pending",
  "unsafeToFutureCancelable cancel", "dispatcher canceled future", "Dispatcher promise",
  "Dispatcher future cancel never", "dispatcher cancelation future result", "Dispatcher
  self-cancel", "unsafeToFuture canceled", "timeout uncancelable canceled", "timeout never
  completes canceled", "timeout hang self-cancel", "guaranteeCase finalizer throws", "onError
  finalizer throws error lost", "timeout canceled", "finalizer exception".
- Issues with results: "Dispatcher cancel" (#4541, #3981, #3501, #2537, #1714), "Dispatcher
  Future" (#3131), "unsafeRunCancelable" (#4069, #1571, #1161), "Dispatcher hang" (#2448, open:
  point 3 is the self-cancel case), "self-cancel" (#3898, closed: the cancel Future hung, fixed by
  PR #3900 and #3923; #3456; #4488), "canceled never" (#3396, #3359).
- PRs: "Dispatcher CancellationException" 0; "unsafeToFutureCancelable" (#4216, #3923, #3593,
  #3487, #3579, #1836); "Dispatcher cancel" (#4386, #4012, #3991, #3156); "Dispatcher Future" 0.
- `DispatcherSuite.scala` at v3.7.1 never checks the result Future after a cancel.

## Lean

- Fixed twin 33 in `Std/Dispatcher.lean`: `E.promF`, `DL.promBodyF` (tag 58), `cancelExErr`
  (code 9000005). v = 0 is unchanged.
- `Props/Phase8/DispatcherFuture.lean`: `futFailed`, `dispCanceledFutureFailsV`,
  `dispCanceledFutureFails` (harness `cancelInp` of `Props/Phase7/Dispatcher.lean`).
- `Proofs/Phase8/DispatcherFuture.lean` (heavy): refutation on run R29 (389 micro-steps), twin
  on R35 (new, `tools/DispRuns/gen.py 35`, 393 micro-steps, chunks at 106, 203, 303), wrong
  functions 5 (R30) and 7 (R31).
- Model check before the proof (`#eval`, scratch): v0 pending, v5/v7 status 2 and success, v33
  failure; same pattern for the schedules `sched 3 300`, `sched 7 300` and `cancelInp [1, 1]`.

## Process notes

- The base commit had a syntax error in `RegistryHeavy.lean:281` (quotes in the Q6 note); fixed
  as the orchestrator said (commit f2588b9).
- Last chunk modules (R29, R30S3) take about 96 s each (the `rfl` that joins the chunks); first
  chunks about 35 s and 6.9 GB.
