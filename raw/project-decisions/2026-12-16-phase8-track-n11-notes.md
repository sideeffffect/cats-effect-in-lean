# Phase 8 batch 8.16, track N11: notes (2026-12-16)

Source note of track N11 (review batch 35 N2; eleventh search round). Branch `feat/search-n11`.

## Review 35 N2: `bracketCase` case of `core.IO.guaranteeCase.finalizerErrorKeepsPrimary`

Decision: add the case (option 1), because the `bracketCase` path has the same cause.
`IO#bracketCase` = `IO.bracketFull(_ => this)(use)(release)` (`IO.scala:370-371`), and `bracketFull`
runs `IO.defer(poll(use(a))).guaranteeCase(release(a, _))` (`IO.scala:1826-1830`). The finalizer of
`guaranteeCase` is the closure `release(a, _)`; its call on `Outcome.errored(e)` in the `onError`
handler (`IO.scala:527`) calls the user `release`. A throw leaves the handler before `.reportError`.

Change (light module, no model change, `Model/Bracket.lean` unchanged):

- `Props/Phase8/FinalizerThrowRaise.lean`: the old statement is now `guaranteeCaseKeepsPrimary`
  (same body). New `bracketCaseKeepsPrimary`: source `ioOf s = IO.pure(a)`, `use(a)` returns
  `IO.raiseError(e1)` (`UseRaises`), `release` on `(a, Errored(e1))` throws `t` or returns
  `IO.raiseError(t)` (`FailsWithOn`), `release` on `(a, Canceled)` returns a program, `WellFormed`
  of the source, `UserFnOK use`, `UserFnOK rel` (`WellFormed` of `bracketCaseIO` as a root is never
  true, decision 58). This is the `IO#bracket` Scaladoc example (`IO.scala:308-324`). The registered
  `finalizerErrorKeepsPrimary` is the conjunction of the two parts.
- `Proofs/Phase8/FinalizerThrowRaise.lean`: user id 6 = `use` (`_ => IO.raiseError(E1)`); `isErr`
  also accepts `(a, Errored(_))`, so ids 2 and 4 serve as `release`; `ioOf (nat 1) = IO.pure(7)`.

Exact outcome sets (`outcomesPList`, fuel 200, `decide +kernel`):

| Program | Outcome | Reported |
|---|---|---|
| `bc 2`: `IO.pure(7).bracketCase(_ => raise E1)(release throws E2)` | `Errored(E2)` | none |
| `bc 4`: same, release raises E2 (witness `bc_raise_sat`) | `Errored(E1)` | `E2` |
| fixed twin (`fixEnv`), `bc 2` and `bc 4` | `Errored(E1)` | `E2` |

Theorems: `guaranteeCaseKeepsPrimary_refuted`, `bracketCaseKeepsPrimary_refuted` (each part on its
own), `finalizerErrorKeepsPrimary_refuted : ¬ finalizerErrorKeepsPrimary` (from the first part).
Build of the module: 81 s. The reproducer already had the `bracketCase` cases (C), (D).

## Eleventh search round

Areas with the fewest earlier rounds (round tables of tracks N–N10): Supervisor (none; N5 A2 only
audited user calls), the unbounded Dequeue/PQueue under cancel (none; N8 and N9 used the bounded
ones), `IOLocal` (one, N4), `AtomicCell` (two, read only), `parTraverseN_` (deferred in track N row
N2). Kind (a): tests that the maintainers run on some twins only, and throw-vs-raise twins of
CE-0160. Probes on v3.7.1: `spikes/n11-probe/Probe.scala`, `Probe2.scala`, `Probe3.scala`
(scala-cli).

| # | Candidate (source) | Probe result | Outcome |
|---|---|---|---|
| S1 | `QueueSuite` `cancelableTakeTests` ("not lose data on canceled take", "ensure takers are awakened", `QueueSuite.scala:793-892`): run for `Queue.unbounded` (`:391`), not for `Dequeue.unbounded`, `PQueue.unbounded` (`DequeueSuite.scala:207-215`, `PQueueSuite.scala:121-126`) | 200 rounds each on `Queue.unbounded`, `Dequeue.unbounded` (back/front and front/back), `PQueue.unbounded`, `Dequeue.bounded(100)`, `PQueue.bounded(100)`: no lost element, no lost taker | agree; not stated |
| S2 | "synchronous queue - not lose offer when taker is canceled during exchange" (`QueueSuite.scala:85-113`, only `Queue.synchronous`) on `Dequeue.bounded(0)`, `PQueue.bounded(0)` | 300 rounds each: no lost offer | agree; not stated |
| T1 | `Resource.make` / `makeCase` / `onFinalizeCase` release that throws vs raises when `use` fails (twin of CE-0160) | throw: `Left(E2)`, nothing reported; raise: `Left(E1)`, `E2` reported | same cause as CE-0160 (`Resource.fold` uses `F.bracketFull`); added to CE-0160 (`functions`, reproducer cases E, F); not a new record |
| T3 | `IO#onError(pf)`: `pf` throws vs raises (`IO.scala:605-606`) | both `Left(E2)`, nothing reported | agree (`ApplicativeError.onError`, PR #4121); not stated |
| P1 | `parTraverseN` vs `parTraverseN_` vs `parTraverse` vs `parTraverse_` (twins) when a task self-cancels, masked by `IO.uncancelable` (`K/GenConcurrent.scala:145-249`, `:263-337`; `resurface` `:321-325`) | unmasked: all four `Canceled`; masked: `parTraverseN`, `parTraverse`, `parTraverse_` hang, `parTraverseN_` returns (`resurface` uses `poll(F.canceled)`); errors and throwing `f`: all `Errored` | twins disagree only under a mask; the hang is the masked self-cancel idiom (`canceled *> never`), same class as track N7 row T (issue #3396); not filed |
| L1 | `IOLocal#asLocal.local(fa)(f)` and `asLocal[F]` (new in 3.7.0, `IOLocal.scala:247-269`) with a throwing `f` | the program never ends (TestControl `NonTerminationException`, also with `.guarantee`); a pure `f` gives `(2, 1)` | same cause as CE-0144 (`local` calls `self.modify`); new public path added to CE-0144 (`functions`) |
| A1 | `AtomicCell#modify`, `evalModify`, `evalUpdate`: function throws vs raises (`AtomicCell.scala:176-239`) | all `Left(M)`, value unchanged, lock free (a later `set` works) | agree; not stated |
| S3 | `Supervisor#supervise` that races the release (`Supervisor.scala:37-39`, `:98-99`, `:166-174`, `:295-327`), `await` false and true | 490 rounds each: accepted or rejected (`IllegalStateException`); no supervised body ran after the release completed | agree; not stated |

The Concurrent twin of `AtomicCell` (`AtomicCell.concurrent`) is `private[effect]`; the probe runs
only the `Async` implementation that `IO` uses.

Duplicate searches (read-only `gh search issues --repo typelevel/cats-effect`, 2026-12-16): "asLocal
local throw" (0), "asLocal" (0), "IOLocal Local cats-mtl" (0), "parTraverseN_ uncancelable" (0),
"parTraverseN uncancelable hang" (0), "parTraverseN self-cancel" (0), "Resource release throws error
lost" (0), "Resource make release exception" (0), "Dequeue canceled take lose" (0), "Supervisor
supervise release race" (0); "IOLocal" (11 results, titles read: #3100, #3385, #2117 not about a
throwing function); `gh search prs "asLocal"`: #4438 (merged, adds `asLocal[F]`), #3429, #4698.

CE-0160 reproducer rerun with the new cases E and F: `REPRODUCED CE-0160` on 3.7.1 and
3.7.1-89-de84c01 (series/3.x snapshot; `IO.scala`, `IOLocal.scala`, `Resource.scala` unchanged up to
origin/series/3.x `afba151302`).

No new bug record in round 11 (ids CE-0161..CE-0164 and codec namespaces 167–174 are not used).
