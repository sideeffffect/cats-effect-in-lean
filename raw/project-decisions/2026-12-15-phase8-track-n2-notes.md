# Phase 8 batch 8.7, track N2: new candidates, second round (2026-12-15)

Source: own work of the track N2 agent on branch `parameter-name-branch-feat/phase8-b87-track-n2-bug-search` (base `a1ad8c7`), Cats Effect v3.7.1 source at `~/Projects/cats-effect` (read only), scala-cli runs, Lean kernel checks, read-only `gh` searches.

## Candidates (ranked: value, feasibility)

| # | Candidate | Source | Value | Feasibility | Outcome |
|---|---|---|---|---|---|
| T1 | `timeoutTo` / `timeout` of an uncancelable source: the fallback is never evaluated, no `TimeoutException` | Scaladoc `IO.scala:807`, `:843`; `GenTemporal.scala:85`, `:120`; body `IO.scala:850-860` | high (unhedged "never"; the cancel-before-start rule `IOFiber.scala:1386-1389` contradicts it) | high (timeout mirror exists) | refuted, CE-0143 (`d = 0`); `d > 0` open |
| T2 | `timeoutTo` fallback runs masked | issue #4731 (open) | medium | high | known upstream (#4731, maintainer agrees); not stated |
| D1 | `Deferred` (`IODeferred`): `complete` true at most once; every waiting `get` is woken with the value (`DeferredSink` Scaladoc `Deferred.scala`, "notifies any and all readers"); twin `AsyncDeferred` | `core/shared/src/main/scala/cats/effect/IODeferred.scala:20-80`, `kernel/.../Deferred.scala` | medium (core primitive, inventory rows `core.IODeferred.*` todo) | medium | not started (time); code review: model is atomic, `CallbackStack.pack` races are JVM-level (#3940 history); twin differs only in wake order (LIFO vs FIFO, not promised) |
| G1 | `io.guarantee(f) <-> IO.unit.bracket(_ => io)(_ => f)` | `IO.scala:487-491` | low (twin of N4, same shape) | high (clone of N4) | not started; reading: both sides one masked region with `onCancel`, `onError(reportError)`, `flatTap`: expected to hold |
| R1 | `Ref` (`SyncRef`) `access` setter "returns false if the contents changed" | `kernel/.../Ref.scala:66-77` | low | low (Ref is a user effect in the model) | ABA by reference is documented (`Ref.scala:32-35`); not stated |
| S1 | `GenSpawn#never`: `uncancelable(_ => never).start.flatMap(_.cancel) <-> never` | `GenSpawn.scala:283-293` | — | — | hedged in the doc ("ignoring race conditions between start and cancel"); not a candidate |
| A1 | `AtomicCell#evalModify` cancel between `f` and `set` loses the update | `std/.../AtomicCell.scala:207-214` | low | medium | not promised (no atomicity sentence); not stated |

Semaphore, CountDownLatch, CyclicBarrier, Supervisor, Dispatcher Scaladoc sentences: each checked sentence already has a row (CE-0060, `std.Semaphore.*`, `std.CyclicBarrier.*`, `std.Supervisor.*`).

## T1: CE-0143

- Statement `Props/Phase8/TimeoutUncancelable.lean` (harness namespace 152): root `IO.ref(0).flatMap(t => IO.uncancelable(k).timeoutTo(d, t.set(1)))`, `k` user code that ignores the poll (`constProg`) and returns any body. Fallback code = the token handle `Val.ref 0`, so user code cannot name the fallback (decision 58). Claim: token `0` in every observed run. Second statement: the same with `0 < d`.
- Refutation (`decide +kernel`, fuel 100, seconds): body `IO.unit`, `d = 0`, choices `pick 0, 1, 1, 1`: `IO.sleep(0)` = `IO.cede`; the sleep fiber completes before the source fiber runs; `f.cancel` on the unstarted fiber; `execR` completes it `Canceled`; the fallback writes the token.
- Witness for `d > 0`: body `IO.sleep(5)`, `d = 1`, FIFO: token stays `0`. Wrong function (fallback without `f.cancel *> f.join`): token `1` on the same input.
- `lake exe tosmoke 200000 0`: 27,604 distinct bodies; d = 0: 49,942 runs, 1,806 fallback; d > 0: 150,058 runs, 0 violations; wrong 35,693 breaks. `tosmoke 100000 7000000`: d = 0 893 of 24,935; d > 0 0 of 75,065; wrong 18,002. Schedule check: 3,536 distinct 8-pick patterns over 5000 seeds.
- Real library: `reproducers/CE-0143` (TestControl, 200 seeds): `timeout(0)` 53, `timeoutTo(0)` 53, control `timeout(1 ms)` 0; same on 3.7.1-89-de84c01 (series/3.x). `spikes/timeout-uncancelable/Probe.scala`: default runtime `timeout(0)` 10 of 20,000, `timeout(1 ms)` 0 of 20,000; loaded pool `timeout(1 ms)` 0 of 2,000. `Smoke.scala` (random bodies, TestControl): 3000 base 0: d = 0 186 of 750, d > 0 0 of 2250, wrong 533; 20000 base 100000: d = 0 1278 of 5001, d > 0 0 of 14,999, wrong 3611.
- Duplicate search (2026-12-15): see the bug record; none. Related: #4488 (closed, as designed), PR #3123 (closed; djspiewak: unstarted state is fundamental), #4731 (other timeoutTo defect).
- Limit: the model's time moves only when nothing is ready, so `d > 0` cannot show the real-time case (a queued source fiber older than `d`).

## Incidents

- Login expiry stopped the session once; resumed from the worktree state.
- Codec namespaces 150 and 151 were already used by track N (batch 8.6) although decision 84 allocated 150–154 to N2; N2 used 152.
