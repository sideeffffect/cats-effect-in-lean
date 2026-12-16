# Phase 8 batch 8.13, track N8: notes (2026-12-16)

Source note of track N8 (review batch 32 N2, N3, N4; eighth search round). Branch `feat/search-n8`.

## N3: companion row `std.Dispatcher.futureHoldsResult` (open)

- Statement `Props/Phase8/DispatcherValue.lean`, `dispFutureValue = dispFutureValueV 0`: the Phase 7
  Dispatcher harness with a value task (closures namespace 163: `taskV j = enter(j) *>
  ws[j].attempt.flatMap(r => record(j, r) *> IO.fromEither(r))`), every task submitted with
  `unsafeToFutureCancelable`, no cancel, `await = true`. For all user programs `ws`, both kinds,
  any worker count, map order, fuel and `PChoice` schedule: when the root is done, the result
  promise of every task whose program ended with `r` holds `r`.
- Wrong functions (new, `Std/Dispatcher.lean`): variant 34 (the promise always fails with
  `battErr`), variant 35 (the promise always holds `()`). `DL.promBodyW`, `DL.redeemW` (ns 90,
  tags 59, 60), `E.promW` (effNs tag 17). Variant 0 unchanged.
- Kernel runs (chunks, `tools/DispRuns/gen.py --value`, `DumpV.lean`): R01 sequential
  `[pure 7, raiseError e7]` v0 (239 steps): promises `Right(7)`, `Left(e7)`; R02 v34, R03 v35 (same
  input); R04 parallel `[pure 7]`, schedule `sched 14 _` (380 steps). Theorems in
  `Proofs/Phase8/DispatcherValue.lean` (heavy): `futureValue_sat_seq`, `futureValue_sat_par`,
  `futureValue_v34`, `futureValue_v35`.
- Parallel with the FIFO schedule gives no record: the dispatcher closes before the task starts
  (CE-0091 drop). This is why R04 uses a mixed schedule.
- Smoke (`spikes/n8-probe/ValSmoke.lean`): see "Lean smoke" below.
- Real library (`spikes/n8-probe/Probe.scala`, V): 2000 random effects per kind (sequential and
  parallel, `await = true`), each Future read inside the `use` scope (outside, CE-0091 drops the
  unstarted tasks and the probe hangs): every Future equals the effect's outcome, 0 differ.
- Open: a proof needs a state invariant over `SchedP`, as for the other open Dispatcher entries.

## N2: CE-0147 Unstarted path

`reproducers/CE-0147/Repro.scala` scenario (D): `Dispatcher.sequential(await = true)`, a first
effect sleeps 300 ms, a second effect is submitted and canceled before it starts. Output on
v3.7.1, `3.7.1-89-de84c01` (series/3.x) and `3.7.1-15-2f94201` (series/3.7.x):
`first = 1, cancel = (), result = PENDING, ran = false`. The verdict now also needs (D). The
Unstarted cancel path sets `CancelRequested` (`Dispatcher.scala:343-349`) and the worker skips the
task (`:453-454`); the old record said "removes the task" (corrected).

## N4: finalizer function that throws vs one that raises

Probe G (`spikes/n8-probe/Probe.scala`, v3.7.1, default runtime; `E1` = the effect error, `E2` =
the finalizer error, "reported" = errors given to the runtime's `reportFailure`):

| Case | Result | Reported |
|---|---|---|
| G1 `IO#guaranteeCase`, finalizer throws E2 for `Errored` | Left(E2) | [] |
| G2 `IO#guaranteeCase`, finalizer returns `raiseError(E2)` | Left(E1) | [E2] |
| G3 `MonadCancel` default `guaranteeCase` (`MonadCancel.scala:365-372`: an anonymous `MonadCancel[IO, Throwable]` that only forwards the primitives to `IO.asyncForIO`), throws | Left(E2) | [] |
| G4 the same, raises | Left(E1) | [] (swallowed: `handleError(...)(_ => ())`) |
| G5 `IO.unit.bracketCase`, release throws | Left(E2) | [] |
| G6 `IO.unit.bracketCase`, release raises | Left(E1) | [E2] |
| G7 `IO#onError(pf)`, `pf` throws | Left(E2) | [] |
| G8 `IO#onError(pf)`, `pf` raises | Left(E2) | [] |

- Cause: `IO#guaranteeCase` (`IO.scala:523-530`) has `case e => finalizer(Outcome.errored(e)).reportError`
  (`:527`). The call `finalizer(...)` runs when the handler runs, before `.reportError` exists; a
  throw leaves the handler, and the run loop makes it the new error. So the primary error E1 is
  lost and E2 is not reported. A raised E2 goes through `reportError`, which keeps E1.
- Precedent (review batch 32 N4): track N row N3, commits `40a7dde791` ("Add reportError helper and
  use it for onError", 2024-08-22) and `4764d05e48` ("Use reportError when applicable"): the intent
  is to keep the primary error and report the finalizer error.
- `IO#onError(pf)` (`IO.scala:605-606`) has no `reportError`: the raised E2 also replaces E1 (G8).
  So `onError` has no throw-vs-raise asymmetry; `guaranteeCase` and `bracketCase` have it.
- Decision: **candidate, not filed in this track.** It is a twin (throw vs raise of the same
  function; the run-loop convention elsewhere is that a throw in a function equals a
  `raiseError`). It loses an error, not a resource, and it needs a user function that throws
  instead of returning `F`. A Lean refutation needs a fixed-twin variant in `Model/Bracket.lean`
  (a large rebuild of the Bracket modules). Priority if filed: low; `maybe_intended`: possible.
  Next step for a later track: a variant `finalizer` call under `IO.defer` in the model, a
  statement "a finalizer that throws E2 for `Errored(E1)` gives the same outcome as one that
  raises E2", and a reproducer from G1/G2.
- Correction to track N7: its row "F2k (kernel default)" called `MonadCancel[IO].guaranteeCase`,
  which is IO's own instance (`asyncForIO` overrides `guaranteeCase` at `IO.scala:2026-2027`), so it
  was the IO code again. Probe G3/G4 run the kernel default itself (an instance that does not
  override `guaranteeCase`).

## Eighth search round: Dequeue and PQueue (no earlier round)

Areas with no search in rounds N..N7: Semaphore/Mutex, CountDownLatch/CyclicBarrier, Hotswap,
Dequeue/PQueue, memoize; AtomicCell only lightly. This round took Dequeue/PQueue (twins with
`Queue`).

Probe Q (`spikes/n8-probe/Probe.scala`, v3.7.1): `tryTake` while one offerer waits.

| Queue | `tryTake` | Polling 100 ms | `take` |
|---|---|---|---|
| `Queue.bounded(0)` (= synchronous) | Some(1) | | |
| `Queue.synchronous` | Some(1) | | |
| `Dequeue.bounded(0)` | None | none | 1 |
| `PQueue.bounded(0)` | None | none | 1 |

Probe Q2: `size` right after two offers to two waiting takers: `Queue.bounded(1)` 2,
`Queue.bounded(0)` 0, `Dequeue.bounded(1)` 2, `Dequeue.bounded(0)` 2, `PQueue.bounded(0)` 2.

Probe Z (`spikes/n8-probe2/Probe2.scala`, v3.7.1): the three zero-capacity tests of commit
`78138221d1` (QueueSuite.scala:65-135, 155-200).

| Test | `Queue.synchronous` | `Dequeue.bounded(0)` | `PQueue.bounded(0)` |
|---|---|---|---|
| Z1 fifo, 5 offerers, TestControl | [0, 1, 2, 3, 4] | [0, 1, 3, 2, 4], [0, 2, 4, 3, 1] | [0, 1, 4, 3, 2], [0, 2, 1, 3, 4] |
| Z2 taker canceled during the exchange, 2000 rounds: (offer done and value still in the queue, value lost) | (0, 0) | (1737, 0) | (1514, 0) |
| Z3 offerer canceled with a simultaneous take, 200 rounds: hangs | 0 | 0 | 0 |

Z1b (fifo with capacity 1, one element offered first, TestControl): `Queue.bounded(1)` [-1, 0, 2, 4,
1, 3]; `Dequeue.bounded(1)` [-1, 0, 2, 4, 3, 1].

Decisions:

- **Z1 on `Dequeue.bounded(0)`: CE-0148** (filed, low). Twin: CE runs the test "respect fifo order
  with zero capacity" on the bounded `Queue` constructors (QueueSuite.scala:155-167); `Dequeue`
  extends `Queue` and fails it. Lean: `Props/Phase8/DequeueZeroFifo.lean` (namespace 164),
  `dqZeroFifo_refuted` (k = 4, default schedule: [0, 1, 3, 2]); twins `qSync_run`,
  `qBounded0_run` ([0, 1, 2, 3, 4], k = 5); `dqZero3_run` (k = 3 keeps the order). The model with
  k = 5 gives [0, 1, 3, 2, 4], the first real result. Reproducer: v3.7.1, series/3.x, series/3.7.x
  all REPRODUCED (20/20 TestControl runs not FIFO; `Queue.bounded(0)` 0/20).
- **PQueue.bounded(0) Z1:** not in CE-0148's statement. A `PQueue` promises priority order, not
  FIFO. Mentioned in the record as the same code shape.
- **Z1b (capacity 1):** not filed. `Queue.bounded(1)` reorders waiting offerers too, and no CE
  test covers it, so FIFO of waiting offerers is not a general promise. It raises
  `maybe_intended` of CE-0148 to "possible".
- **Q (`tryTake` with capacity 0):** not filed. The same root as Z1 (no hand-off in
  `BoundedDequeue` with capacity 0); `tryTake` is "if an element is available", and a capacity-0
  dequeue holds no element. Kept as a note in CE-0148's area.
- **Z2, Q2 (size above capacity):** not filed. No element is lost (Z2: the value stays in the
  queue); `size` counts elements handed to woken takers, also in `Queue.bounded(1)`; no Scaladoc
  says `size <= capacity`.
- **Z3:** agrees.

## Duplicate searches (read-only `gh`, 2026-12-16)

- `gh search issues --repo typelevel/cats-effect`: "Dequeue bounded 0", "Dequeue capacity zero",
  "Dequeue tryTake", "PQueue bounded 0", "PQueue tryTake", "Dequeue synchronous", "zero capacity
  queue", "Dequeue size capacity", "PQueue capacity", "synchronous queue tryTake", "capacity 0",
  "queue size exceeds capacity", "synchronous fifo", "queue fairness", "offer order", "blocked
  offerers", "fifo bounded queue", "queue fifo", "Dequeue fifo", "Dequeue order", "zero capacity",
  "Dequeue offerers", "PQueue zero", "respect fifo order": 0 results. "bounded(0)" is invalid
  query syntax.
- "Dequeue" (12 results: #4571, #4674, #3544, #1618, #3436, #2499, #4170, #3392, #1217, #1396,
  #243, #1201), "PQueue" (#1618, #3721, #2999, #1395, #1396, #1397), "fifo order" (#4382, #3392,
  #405): none about capacity 0 or offerer order.
- `gh search prs`: "Dequeue" (29), "PQueue" (11), "synchronous" (30), "capacity" (6), "fifo" (9):
  related only PR #3194 ("Reimplemented `Queue.synchronous` to resolve fifo issues", empty body,
  no linked issue) and PR #3606 (two-phase commit for `Queue.synchronous`).

## Lean smoke of `dispFutureValueV`

`spikes/n8-probe/ValSmoke.lean <runs> <fuel> <base> <variants>`: random user programs (pure,
error, self-cancel, sleep, cede; kinds sequential and parallel; random `sched` schedules).

- First run (300 runs, base 1000): v0 0 violations (292 recorded results), v34 292, v35 137. 32
  "other" halts were `illTyped`: the smoke program `.flatMap .cede (.rt .voidK)` was ill-typed (a
  `flatMap` continuation must return a program); fixed to `.map .cede (.rt .voidK)`.
- A run of 1000 runs with all three variants in one process printed nothing before the 30 min
  background limit stopped it (the tool prints only at the end of each variant).
- Second run (500 runs per variant, seed base 3000, one process per variant, fixed program):
  v0 500 done, 456 recorded, 0 violations, 0 other halts, 0 out of fuel; v34 456 violations;
  v35 251 violations.

## Gotchas found

- A `flatMap` continuation in a harness closure must return `.prog (.pure v)`, not `.ret v`
  (`.ret` gives the model's ill-typed abort).
- A Dispatcher probe that awaits a Future after the `use` scope hangs on `await = true` parallel
  dispatchers (CE-0091: unstarted tasks are dropped with "supervisor already shutdown"). Read the
  Futures inside the scope.
- `TestControl.executeEmbed` picks a random seed per run; the order of same-time tasks changes, so
  a reproducer must count over many runs, not compare one list.
- `lake build -j2` is not a lake option ("unknown short option"). Build big run modules one at a
  time under the memory scope.
