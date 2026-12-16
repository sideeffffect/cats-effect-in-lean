# Phase 8 batch 8.15, track N10: notes (2026-12-16)

Source note of track N10 (review batch 34 N3 and N5; tenth search round). Branch `feat/search-n10`.

## Review 34 N3: fixed twin of `Hotswap#swap` (CE-0149)

`Std/HotswapFixedSwap.lean` (light, not imported from the root; precedent `Std/DequeueFixedZero.lean`).
Variant 51 (not Cats Effect code), closure namespace 165. It adapts the one-lock `swap` of v3.6.4
(`std/shared/src/main/scala/cats/effect/std/Hotswap.scala:131-139` at `v3.6.4`) to the v3.7.1
state (`Option[(R, F[Unit])]` in a `NES`): allocate the new resource in one `nes.swap` section, keep
the value that this call allocated, and return it from inside the same lock section (`useAs`), not
from a second `get.use` section. `fixEnv` runs the three new closures (`FL.swapBody`, `FL.swapK`,
`FL.useAs`) and the `swap` method of a variant-51 object; every other closure is the mirror.
`Std/Hotswap.lean` (variant 0) is unchanged.

Kernel runs (`Proofs/Phase8/HotswapSwapOwnRuns/R_fix_ref.lean`, `R_fix_clr.lean`; generator
`tools/HsRuns/gen_n9.py`, dump `tools/HsRuns/Dump.lean`), same inputs and schedule as the CE-0149
refutation (`pick 0` x 109, `preempt`, FIFO, fuel 900):

| Run | Steps | Halt | Fiber 0 swap | Other fiber | Instances |
|---|---|---|---|---|---|
| `fix_ref` ([swap 1], [swap 2]) | 263 | `Succeeded(())` | `Right(0)`, instance 0 of resource 1 | `Right(1)`, instance 1 of resource 2 | own |
| `fix_clr` ([swap 1], [clear]) | 245 | `Succeeded(())` | `Right(0)`, instance 0 of resource 1 | `clear` gives `Right(())` | own |

`Proofs/Phase8/HotswapSwapOwnFixed.lean` (heavy root): `fix_ref_own`, `fix_clr_own` (the conclusion of
`hsSwapOwn` on these runs), `own_ref_not`, `own_clr_not` (variant 0 breaks it on the same runs).
Build: `R_fix_ref` 81 s, 5.8 GB; `R_fix_clr` 140 s, 5.5 GB. `check_heavy_module.sh` exit 0.

Schedule search (`spikes/n10-probe/HsFixSched.lean`, compiled as a temporary exe, not committed in
the lakefile):
130 schedules per input (`pick 0` x k, `preempt`, FIFO, k = 0..129, fuel 900; every run stops).

| Input | Variant 0 (v3.7.1) | Variant 51 (fixed twin) |
|---|---|---|
| [swap 1], [swap 2] | 109 ok, 21 broken (k = 109..129) | 130 ok, 0 broken |
| [swap 1], [clear] | 109 ok, 21 broken (k = 109..129) | 130 ok, 0 broken |

A first run with k = 0..399 wrote no line in 21 min (stdout to a file is buffered until exit) and was stopped by PID; a check run with k = 0..2 took 13 s.

Limit: this is evidence on two inputs and one family of schedules (one preemption point), not a proof
for all schedules.

## Review 34 N5: finalizer throw vs raise, settled (option a)

Decision: settle it with a variant-0 refutation. `Model/Bracket.lean` already mirrors the eager call
`finalizer(Outcome.errored(e))` in the `onError` handler (`IO.scala:527`): the throw of the user
function is the throw of the handler closure. So no change of `Model/Bracket.lean` is needed and no
heavy module is rebuilt. The fixed twin is a wrapper environment (`fixEnv`, namespace 166), not a
model variant.

Result: CE-0160 (`core.IO.guaranteeCase.finalizerErrorKeepsPrimary`, refuted). Exact outcome sets
(kernel): throw form `{Errored(E2), no report}`, raise form `{Errored(E1), [E2]}` (witness), kernel
default raise form `{Errored(E1), []}` (wrong function), fixed twin both forms `{Errored(E1), [E2]}`.
Reproducer `reproducers/CE-0160/Repro.scala`: REPRODUCED on 3.7.1, series/3.x
(3.7.1-89-de84c01), series/3.7.x (3.7.1-15-2f94201), 3.6.3, 3.5.7.

Duplicate search: see `bugs/CE-0160.yaml` (`duplicates`). No direct hit; related #1494, #1535,
#3609 / PR #3610, PR #4121.

## Tenth search round

Areas with the fewest earlier rounds (round tables of tracks N–N9): Queue families (none), SyncIO
(none), the IO finalizer region (N5 A4, N7 F only), MapRef (none; Phase 7 track M twins).
Probes on the real library v3.7.1: `spikes/n10-probe/Probe.scala`, `Probe2.scala` (scala-cli).

| # | Candidate (source) | Probe result | Outcome |
|---|---|---|---|
| R1 | `tryTakeN(Some(0))` on every queue kind (twins: `QueueSource.tryTakeN`, `BaseBoundedAsyncQueue.tryTakeN` `Queue.scala:700-701`, `Dequeue._tryTakeN` `Dequeue.scala:359-384`, `PQueue`) | all 7 kinds throw `IllegalArgumentException` eagerly (outside `F`) | agree; not stated |
| R2 | `finalizer(Outcome.canceled)` is called on every run (`IO.scala:525`, `K/MonadCancel.scala:367`; `Resource.makeCase`) | throw for `Canceled` fails a successful `IO.pure(1)` (E, G, G2, J); the function is called for `Canceled` and then `Succeeded` on each run (I, I2, J2); raise form `Right(1)` (F) | same class as track N5 A4 / X3 (decided not filed: deterministic, compiler warns, IO and kernel agree); no new information that changes it |
| R3 | `SyncIO` (kernel default `guaranteeCase`) throw vs raise for `Errored` (twin of CE-0160) | throw gives `E2`, raise gives `E1` (K, K2), no report (no runtime) | same cause as CE-0160; added to its `maybe_intended`; not a separate record |
| R4 | `MonadCancel.Uncancelable#uncancelable` = `body(IdPoll)` (`K/MonadCancel.scala:608-609`), used by `SyncIO`; twin `IO.uncancelable` (suspended) | `SyncIO`: body runs once at build time, not per run (C: 1 after build, 1 after two runs); a throw escapes `.attempt` (B); `IO`: 0 at build, 2 after two runs (D), throw is `Left` (A) | not filed: design since `8925a34577` (configurable root scope); `SyncIO` has no cancelation, the laws hold for a pure body; a body with effects or a throw breaks the purity contract of the function (N5 X class) |
| R5 | `MapRef` `access` twins (by-equality `replace` vs by-reference `compareAndSet`) | read only | covered by track M (CE-0130, documentation gap, review batch 20); not repeated |

Duplicate searches (read-only `gh search issues/prs --repo typelevel/cats-effect`): "SyncIO
uncancelable" (0), "Uncancelable body eagerly" (0), "IdPoll" (PR #4600, an allocation change only),
"guaranteeCase finalizer Canceled eagerly" (0), "tryTakeN maxN IllegalArgumentException" (0).

No new bug record in round 10. CE-0160 is the only new record of the track.
