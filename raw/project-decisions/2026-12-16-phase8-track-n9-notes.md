# Phase 8 batch 8.14, track N9: notes (2026-12-16)

Source note of track N9 (review batch 33 N3; ninth search round). Branch `feat/search-n9`.

## Review 33 N3: CE-0148 with k = 4 and more runs

New reproducer (`reproducers/CE-0148/Repro.scala`): for k = 4 (the Lean refutation) and k = 5 (the
CE test), 20 TestControl runs (random seed per run) and 20 default-runtime runs (50 ms steps) on
`Dequeue.bounded(0)`, the twin `Queue.bounded(0)` on both, `PQueue.bounded(0)` as information;
k = 2 and k = 3 as information. REPRODUCED needs a non-FIFO run in (A) and in (B) for both k, and
no non-FIFO run of the twin.

Runs not in FIFO order (`Dequeue.bounded(0)`):

| k | v3.7.1 TestControl | v3.7.1 default | series/3.x TestControl | series/3.x default |
|---|---|---|---|---|
| 2 | 0/20 | 0/20 | 0/20 | 0/20 |
| 3 | 11/20 | 6/20 | 6/20 | 8/20 |
| 4 | 16/20 | 19/20 | 17/20 | 17/20 |
| 5 | 19/20 | 20/20 | 19/20 | 20/20 |

`Queue.bounded(0)`: 0/20 on every row. Both versions: REPRODUCED CE-0148. A first version with 5
default-runtime runs gave k = 4 2/5 (too few to be stable), so the final version uses 20.

Finding: k = 3 also breaks on the real library. The record said "with 3 or fewer waiting offerers
the default schedule keeps the order" (true for the model's default schedule, `dqZero3_run`, but
the real library uses other interleavings). `ordinary_inputs` now gives the table above.

Fixed twin (`Std/DequeueFixedZero.lean`, variant 71): `fixEnv` runs `DL.takeMod` of a variant-71
object with the check `size - 1 < capacity` of `Queue.scala:441` in the `D:208-212` case, and
everything else as `Dequeue.env` (`Std/Dequeue.lean` not changed, so no heavy module that
imports it needs a rebuild). `Proofs/Phase8/DequeueZeroFifoFixed.lean` (heavy): `fixed4_run`
(k = 4, `[0, 1, 2, 3]`) and `fixed5_run` (k = 5), default schedule, kernel.

## Ninth search round

Round tables of `wiki/methodology/phase8-search.md` (rounds N..N8): no round searched
Semaphore/Mutex, CountDownLatch/CyclicBarrier or Hotswap (Hotswap only as a CE-0145 follow-up,
`Hotswap#swap` leak of `allocatedCase`). This round took them, twins first.

Probe `spikes/n9-probe/Probe.scala` (v3.7.1; 50 runs each unless noted):

| # | Case | Result |
|---|---|---|
| H1 | two fibers `Hotswap#swap` at the same time (`Hotswap.create`) | TestControl: 50/50 `(1, 2)`; default runtime: 3 `(1, 2)`, 27 `(1, 1)`, 20 `(2, 2)` |
| H2 | `swap(r1)` with a concurrent `clear` | TestControl 50/50 `Right(1)`; default runtime 25 `Right(1)`, 25 `NoSuchElementException` |
| H3 | H1 with the allocation order recorded | TestControl: swaps return their own resource in both orders |
| M1 | `MutexSuite.scala:187-209` FIFO test on `Mutex` and on the documented twin `Semaphore(1).permit` | both 50/50 FIFO (TestControl) |
| M2 | `MutexSuite.scala:121-133` canceled waiters | both 50/50 `()` |
| M3 | `MutexSuite.scala:164-185` concurrent cancels during release, 200 rounds | both 3/3 `()` (default runtime) |
| M4 | `MutexSuite.scala:145-161` canceled acquire, 300 rounds | both 3/3 `()` |

Read, not probed: `CyclicBarrier` race 1 (a released waiter canceled before it runs ends
`Canceled` but counts for the trip): known model fact (`wiki/cats-effect/latch-barrier-model.md`),
the usual "cancel after the action finished" shape; `CyclicBarrierSuite.scala:80-100` tests the
epoch check, which the model has. `AtomicCell` `async`/`concurrent` twins: same code shape
(`lock.surround`, user function inside `flatMap`); no difference found by reading. Not filed.

### H1/H2: CE-0149 (filed)

- Cause: `Hotswap.create` (`Hotswap.scala:105-119`) since 3.7.0: `swap = nes.swap(next.map(_.some))
  *> get.use(_.get.pure[F])` (`:109-113`), two lock sections. v3.6.4 returned its own `r`
  (`Hotswap.scala:136` at `v3.6.4`). Git: `e8f30033ff` "Add Hotswap2", `93cf267277` "Switch back to
  NonEmptyHotswap" (PR #4267, merged 2025-07-23).
- The track H raw note (`raw/cats-effect/2026-11-30-track-h-hotswap-notes.md`, "Other
  observation") named this shape but did not check it on the real library; statement 4 allows the
  `NoSuchElementException` in fiber results, and no statement claimed the returned value.
- PR #4267 review: "I believe you can do `swap *> get.use(pure)`. It's leaking, but that's exactly
  the point." The leak there is the `R` outside the lock (true in 3.6 too); the wrong `R` and the
  raise are not discussed. "The original `Hotswap` API is broken" (armanbilge).
- Reproducer `reproducers/CE-0149/Repro.scala` (default runtime, 200 rounds): v3.7.1 (A) 181/200,
  (B) 93/200; series/3.x (`3.7.1-89-de84c01`) 134/200, 98/200; series/3.7.x (`3.7.1-15-2f94201`)
  181/200, 89/200; v3.6.4 0/200, 0/200 (NOT REPRODUCED). TestControl does not show it (each fiber
  runs its whole `swap` without a switch).
- Lean: `Props/Phase8/HotswapSwapOwn.lean` (`hsSwapOwnV`; harness of track H; kinds 2 and 3; pure
  user programs, no cancels, no late ops). Model schedule search (`spikes/n9-probe/HsSched.lean`,
  compiled through a temporary `lean_exe`, not committed): from the FIFO run, `preempt` at
  micro-step k, then FIFO; two swaps: k = 75 swaps the results (each fiber gets the other's
  instance), k = 109 gives fiber 0 instance 1 (resource 2), k = 0, 90, 146 are correct; swap and
  clear: k = 109 gives `NoSuchElementException`. Kernel runs (`tools/HsRuns/gen_n9.py`, chunks of
  70): `own_ref` (351 micro-steps), `own_clr` (298), `own_w` (FIFO, 321), `own_v7` (variant 7, 197).
  Theorems (`Proofs/Phase8/HotswapSwapOwn.lean`, heavy): `hsSwapOwn_refuted`,
  `hsSwapOwn_refuted_clear`, `ce0149_wrong_instance`, `swapOwn_sat`, `swapOwn_v7`.
- `runP_fifo_prefix` (`Proofs/Phase8/HotswapSwapOwnCommon.lean`): `k` choices `pick 0` are the FIFO
  run of `k` steps, so a chunked run with one `preempt` reuses the FIFO chunks.

### F: finalizer throw vs raise (track N8 N4): not settled

A fixed-twin variant needs a change of `Model/Bracket.lean` (8 files import it directly; most
heavy batteries import it through `Std/Hotswap.lean`, `ResourceUse` and others), so every heavy
module above it needs a rebuild and a new heavy check. Not cheap: left for a later track, as the
N8 notes say.

## Duplicate searches (read-only `gh`, 2026-12-16)

- `gh search issues --repo typelevel/cats-effect`: "Hotswap swap" (#3802), "Hotswap concurrent",
  "Hotswap NoSuchElementException", "Hotswap returns", "Hotswap clear", "Hotswap race", "Hotswap
  deprecated", "swap wrong resource": 0 results; "NonEmptyHotswap" (#4268); "Hotswap get" (#3802,
  #3884, #3840, #3635); "Hotswap" (#3527, #1863, #4268, #3802, #3884, #3840, #3473, #3635, #2050,
  #1325); "Hotswap2" (#2050). None about the result of `swap` under concurrency.
- `gh search prs`: "Hotswap" (18 results), "NonEmptyHotswap" (#4267). PR #4267 body and review
  comments read (`gh pr view 4267`, `gh api repos/typelevel/cats-effect/pulls/4267/comments`).

## Gotchas

- `lean --run` of a schedule search over a Hotswap run is slow (about 20 s per 2000-step run);
  a temporary `lean_exe` (compiled) did 400 runs in a few minutes.
- `pgrep -f <pattern>` also matches the shell that runs it; stop processes only by a PID that you
  checked (AGENTS rule), never by a pattern.
- Copying `.lake` from a worktree at a nearby commit avoids a full rebuild (lake checks the
  traces).
