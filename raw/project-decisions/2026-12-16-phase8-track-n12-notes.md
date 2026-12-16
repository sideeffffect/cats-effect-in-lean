# Phase 8 batch 8.17, track N12: notes (2026-12-16)

Source note of track N12 (review batch 36 N1, N4, N6; twelfth search round). Branch `feat/search-n12`.
Probes run with scala-cli on Cats Effect v3.7.1 unless a line says otherwise. Probe files:
`spikes/n12-probe/ProbeN1.scala`, `ProbeR.scala`, `ProbeE.scala`.

## Review 36 N1: CE-0160 Resource claims

Source at v3.7.1 (checked with `git show v3.7.1:...`):

- `Resource.make(acquire)(release)` = `apply[F, A](acquire.map(a => a -> release(a)))`
  (`kernel/.../Resource.scala:900-902`); `apply` keeps the built `F[Unit]` (`:826-831`). So
  `release(a)` is called when the acquire ends.
- `Resource.makeCase` = `applyCase(acquire.map(a => (a, e => release(a, e))))` (`:917-920`): the
  call waits for the exit case.
- `onFinalizeCase(f)` = `Resource.makeCase(F.unit)((_, ec) => f(ec)).flatMap(_ => this)` (`:443-444`).
- `Resource.fold` runs `Allocate` through `F.bracketFull(resource)(...)((..., outcome) =>
  onRelease(release, ExitCase.fromOutcome(outcome)))` (`:174-182`). `IO.bracketFull`
  (`IO.scala:1826-1830`) calls `guaranteeCase(release(a, _))`; `guaranteeCase` calls the finalizer
  first with `Outcome.canceled` (`IO.scala:525`, eager) and with `Outcome.errored(e)` in the
  `onError` handler (`:527`, the CE-0160 path).

Probe `ProbeN1` (source `IO { useRan += 1 } *> IO.raiseError(E1)`; "reported" = errors given to
the `ExecutionContext`'s `reportFailure`):

| Probe | Program | Result | Reported | `use` ran |
|---|---|---|---|---|
| T4a | `makeCase(IO.unit)` release throws E2 for `Errored` only | `Left(E2)` | none | 1 |
| T4b | same, release raises E2 for `Errored` | `Left(E1)` | `E2` | 1 |
| T1a | `make(IO.unit)` release always throws E2 | `Left(E2)` | none | 0 |
| T1b | `make(IO.unit)` release raises E2 | `Left(E1)` | `E2` | 1 |
| T2a | `onFinalizeCase` f always throws E2 | `Left(E2)` | none | 0 |
| T2c | `onFinalizeCase` f throws E2 for `Errored` only | `Left(E2)` | none | 1 |
| T2d | `onFinalizeCase` f raises E2 for `Errored` | `Left(E1)` | `E2` | 1 |

T4a and T2c are the CE-0160 path (`use` ran, then the release call for `Errored` threw). T1a and
T2a never run `use`: T1a throws at acquire (eager `release(a)`), T2a throws at the eager
`Outcome.canceled` call. This confirms review 36 N1.

Changes: `reproducers/CE-0160/Repro.scala` cases (E) and (F) now use `Resource.makeCase` with a
release that throws / raises E2 for `ExitCase.Errored` only; the condition (`A ≠ B || C ≠ D`) is
unchanged. `bugs/CE-0160.yaml`: `functions` line and the output comment fixed.

`scripts/run_reproducers.sh CE-0160`: v3.7.1 and `CE_VERSION=3.7.1-89-de84c01` (series/3.x snapshot
of `de84c01f76`; origin/series/3.x `afba151302` changes only kernel `Async.scala` and
`GenSpawnInstances.scala` since then) both print
`(E) Resource.makeCase, release throws E2: result Left(Repro$E: E2), reported List()`,
`(F) Resource.makeCase, release raises E2: result Left(Repro$E: E1), reported List(E2)` and
`REPRODUCED CE-0160` as the last line (exit 0).

## Review 36 N4: axiom check of `bracketCaseKeepsPrimary_refuted`

How the checks cover theorems (read from the code):

- `lake exe audit` (`tools/Audit/Core.lean:98-100`, `:131`, `:149`) runs `collectAxioms` on the
  registered `prop` and `thm` of each entry. `collectAxioms` follows every constant that the proof
  term uses. An unregistered theorem is covered only if a registered theorem uses it.
- CI lean-action `axiom-audit` (root `CatsEffectInLean`, `ci.yml:36-38`) checks every declaration of
  the library (`raw/lean-tooling/lean-action-readme.md:397`), so the light module was already
  covered there; heavy modules get `tools/ModuleAxioms.lean` (every constant).

Change: `finalizerErrorKeepsPrimary_refuted` is now
`fun h => And.left (⟨guaranteeCaseKeepsPrimary_refuted h.1, bracketCaseKeepsPrimary_refuted h.2⟩ : False ∧ False)`.
Same type (`¬ finalizerErrorKeepsPrimary`); `#print` shows both refutations in the term, so the
registry audit now checks the axioms of both parts. `#print axioms` of both theorems:
`[propext, Classical.choice, Quot.sound]`. Module build: 95 s (light module, default target).

## Review 36 N6: CE-0144 `asLocal`

`git show <tag>:core/shared/src/main/scala/cats/effect/IOLocal.scala | grep 'def asLocal'`:
v3.5.7 none; v3.6.0 and v3.6.3 `:243` `asLocal: Local[IO, A]` (body
`self.modify(e => f(e) -> e).bracket(Function.const(iob))(self.set)`, the same CE-0144 path);
v3.7.0 and v3.7.1 `:247` `asLocal` and `:263` `asLocal[F]`. The CE-0144 `functions` line and
`wiki/cats-effect/iolocal-model.md` now say "`asLocal` since 3.6.0, `asLocal[F]` new in 3.7.0".
The line was also a YAML mapping by accident (an unquoted `: `); it is now a quoted string.

## Twelfth search round

Earlier rounds per area (round tables of tracks N–N11 in `wiki/methodology/phase8-search.md`):
memoize 0, scheduler 0, Semaphore/Mutex 1 (N9), latch/barrier 1 (N9, read only), SyncIO 1 (N10);
Resource concurrency combinators (`race`, `both`, `start`, `racePair` of `Resource`) only read in N4
R1/R2. Method: version twins (v3.6.3 → v3.7.1 diff of std/kernel/core), tests that upstream runs for
some combinators only, throw-vs-raise twins.

| # | Candidate (source) | Probe result | Outcome |
|---|---|---|---|
| R | issue #4489 Resource leak tests (`ResourceSpec` at v3.7.1, added in `88d3a8587c`, `c2ab728ac3`) run only for `timeout` and `Spawn[Resource].racePair`; same check (counter +1 at acquire, -1 at release, 0 after `use_`) on `timeoutTo`, `race` (4 shapes), `raceOutcome`, `both` (2), `bothOutcome`, `parTupled`, `racePair` + cancel, `start.cancel`, `start.join`, `memoize` (2); acquire sleeps 0/1/2 ms | 300 runs each, 0 leaks | agree; not stated |
| E | an error that `Spawn[Resource]` combinators return (`raceOutcome`, `racePair`, `bothOutcome`) is also reported as an unhandled fiber error (`IOFiber.scala:1099-1104`); twin: `IO`'s native `racePair` | 200 runs each, two runs on v3.7.1: `Resource` `raceOutcome(raise, never)` 200/200 reported, `racePair` + cancel 198/200, `bothOutcome` 46 and 29; `IO` twins 0; `Resource#race`, `Resource#both` (own implementations, `Resource.scala:286`, `:320`) 0; `Spawn[OptionT[IO, *]].raceOutcome` 0 (the `OptionT` instance calls `super.racePair`, `GenConcurrent.scala:483-488`, but this path did not report); same pattern on 3.5.7, 3.6.3, 3.7.1-89-de84c01. Kernel default `racePair`: `GenConcurrent.scala:339-364` (`start(guaranteeCase(fa)(...))`, then `join` after the result) | duplicate of open issue #4697 (`Resource#allocate` that fails produces `reportFailure` under timeout; cause in the thread: `Resource`'s `Concurrent` uses the default `racePair`; fix PR #4712); related #2962 (closed), #3085 (open); not filed |
| S | `Semaphore#count` counts canceled waiters (version twin: 3.6.3 removed them at cancel; PR #4648 "O(1) cancelation", `643ba33566`) | read only | already CE-0060; not repeated |
| V | invalid arguments of std constructors and methods: throw vs raise twins (`CountDownLatch`, `CyclicBarrier`, `Queue`/`Dequeue`/`PQueue` capacities, `Semaphore#acquireN`/`releaseN`/`tryAcquireN`, `MapRef` shards) | read only: all `throw`/`require` at call time, none raised in `F`, none accepted | agree; not stated |
| Mu | Mutex and `Semaphore(1).permit` on 3.6.3 (Mutex `AsyncImpl`) vs 3.7.1 (`LockQueue`), track N9 probe M1–M4 rerun | 3.6.3: M1 FIFO 50/50, M2 50/50, M3 3/3, M4 3/3 for both; same as 3.7.1 | agree; not stated |
| M1 | `memoize` (`GenConcurrent.scala:33-112`): "if all `get`s are canceled prior to `fa` completing, it will be canceled and evaluated again"; window: the last `get` is canceled after `fa` ends but before `tryComplete` stores the result, so `fa` runs again although it completed | read only: the window is a few steps of one fiber with no async boundary (`guaranteeCase` + `SyncRef.update`); TestControl cannot reach it, a real runtime rarely | not stated; candidate for a model run of `Model/Memoize.lean` with a cancel in the schedule (`core.IO.memoize.atMostOnce` has no cancel) |

Duplicate searches (read-only `gh search issues --repo typelevel/cats-effect`, 2026-12-16):
"reportUnhandledFiberErrors" (0), "unhandled fiber error Resource" (0), "Resource raceOutcome" (0),
"Resource racePair" (0), "racePair reportFailure" (0), "unhandled error racePair" (0),
"raceOutcome reported" (0), "Resource bothOutcome" (0), "spurious unhandled error" (0),
"unhandled fiber errors race" (0), "reportFailure Resource race" (0), "Spawn Resource error
reported" (0); "unhandled" (11 results, titles read), "racePair" (37, titles read: #4697),
"reportFailure" (13: #4697, #4734, #2962), "unhandled error" (8). Read with comments: #4697, #2962,
#3085. Control query "guaranteeCase" (17 results, as in track N10) shows that the search works.

No new bug record in round 12 (ids CE-0161..CE-0164 and codec namespaces 167–174 are not used).
No new Lean module, no heavy module.

Other observation: the YAML of `bugs/CE-0140`, `CE-0141`, `CE-0142`, `CE-0148`, `CE-0149` also has a
`functions` item that parses as a mapping (unquoted `: `). Not changed here (not in the scope of
this track).
