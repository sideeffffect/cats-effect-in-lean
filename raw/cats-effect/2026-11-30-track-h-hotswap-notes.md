# Track H (Hotswap) notes, 2026-11-30

Source: own reading of Cats Effect v3.7.1 (`std/shared/src/main/scala/cats/effect/std/NonEmptyHotswap.scala`,
`Hotswap.scala`, `kernel/.../Resource.scala`, `std/.../Semaphore.scala`), own Lean, difftest and
scala-cli runs, `gh search` (read only). Phase 7 batch 7.3, track H (decisions 68-69).

## Code facts

- `Hotswap` is deprecated since 3.7.0. `Hotswap.create` = `NonEmptyHotswap.empty.map(nes => new
  Hotswap { swap = nes.swap(next.map(_.some)) *> get.use(_.get.pure[F]); get = nes.getOpt; clear =
  nes.clear })`. The code comment says the `swap` result "leaks the contents of the Resource"
  (it is read after the lease ended), on purpose.
- `NonEmptyHotswap` = a `Semaphore(Long.MaxValue)`: `get` takes 1 permit (shared lock), `swap` and
  the final finalizer take all permits (`exclusive`). State `Ref`: `Acquired(r, fin)` or `Finalized`.
- `get` = `Resource.makeFull { poll => poll(semaphore.acquire) *> state.get.flatMap { case
  Acquired(r, _) => F.pure(r); case _ => raise(...) } }(_ => semaphore.release)`. `makeFull`
  registers the release only after a successful acquire.
- `getOpt` uses `hs.get.allocatedCase` and releases the lease at once when the value is `None`.

## CE-0100 (found by reading, then reproduced)

`get` after the close raises "Hotswap already finalized" but keeps its permit. A later `swap` or
`clear` waits forever in `acquireN(Long.MaxValue)`; the resource it acquired stays open (released
only if the caller cancels). Without the `get`, `swap` raises "Cannot swap after finalization" and
releases. Reproduced on v3.7.1, series/3.x (3.7.1-89-de84c01), series/3.7.x (3.7.1-15-2f94201):
TestControl and default runtime. No upstream duplicate (queries in `bugs/CE-0100.yaml`).

## CE-0100, scenario D (later the same day)

The difftest self-test failed its bound on blocked + fuel outcomes (25.0%, baseline 24.8%). The extra
blocked case (`g20261110-378`) was a Scala v3.7.1 run: an unjoined fiber whose `get` raced the close.
Cause: the same kept permit; a `get` between `semaphore.acquire` and `state.get` when the finalizer
does `getAndSet(Finalized)` keeps the permit, and the finalizer waits forever. Default runtime, 4
fibers calling `get.use_` 200 times, close after 50 µs: 40/40 runs hang (release still pending
3 s later, `get` fibers stuck behind it); a copy of `NonEmptyHotswap` with `semaphore.release *>
raise`: 0/40, the gets fail with "Hotswap already finalized". TestControl (seeds 0..49) did not
hit the window (no preemption between the two steps). Generator: in the default mix (`p_hs` ×
weight < 1) `tpl_hs` joins every fiber and omits the late CE-0100 shape; the boosted difftest run
(`p_hs` × weight ≥ 1) gives the same cases (3,012 sampled, identical). Selftest then 24.8%.

## Other observation (not a registered bug)

`Hotswap#swap` (deprecated) runs `nes.swap` and then `get.use(_.get.pure[F])` as two steps. A
`clear` from another fiber between them makes `_.get` throw `NoSuchElementException`, although
the swap succeeded; a concurrent `swap` makes it return the other fiber's resource. The code
comment says the API is kept "to satisfy the mistakes of the old API". Statement 4 allows the
`NoSuchElementException`; no statement claims the returned value under concurrency. Not checked
against the real library yet.

## Model and difftest

- The mirror folds every `Resource` of the file by hand (`makeFull`, `make`, `mapK(poll)`,
  `onCancel`, `allocatedCase`, `surround`, `use`) and reuses the track Res mirror for the user
  resources (`ResourceUse.allocatedIO`; `next.map(_.some)` is a `Bind` with the closure
  `HL.someK`).
- Difftest model bug: `raise(...)` (= `F.raiseError`, an `Error` node) was first modelled as a
  throw of the lambda. That is one run-loop iteration less: 7 of 1,500 cases had a different
  `steps`/`schedule` under small auto-yield thresholds (late `get` after the close). Fixed; the 7
  cases agree.
- `attempt` of the difftest catches only `UserError`s, so a late op that raises a library exception
  ends the program. The CE-0100 shape is generated as a late `get` in an unjoined fiber, then a late
  `swap` in the root: both sides stop `blocked`.
- Kernel cost: one run of about 200 micro-steps with `decide +kernel` takes about 65 s and 6.5 GB.
  A conjunction of several observations of the same run evaluates the run once per observation
  (no sharing): 212 s and 10 GB for three. A module of three one-observation facts still peaked at
  10.1 GB (a longer run). So the runs are checked in chunks of 70 micro-steps (state literals,
  as track P7D): about 35 s and 4.4 GB per chunk. The `Repr` of a state inside a task (`cur = some
  {...}`) is not valid Lean syntax when it spans lines (field columns); one line
  (`Format.pretty _ 1000000`) parses. The root runs about 150 micro-steps without a task switch,
  so chunk boundaries cannot wait for `cur = none`.
