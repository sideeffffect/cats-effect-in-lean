# Track A (AtomicCell) notes, Phase 7 batch 7.3 (2026-11-30)

Source: own reading of `std/shared/src/main/scala/cats/effect/std/AtomicCell.scala` at v3.7.1
(`~/Projects/cats-effect`, detached at `v3.7.1`; `AC` below), `kernel/.../Ref.scala`,
`kernel/jvm-native/.../SyncRef.scala`, `kernel/.../Resource.scala:572-573`, `core/.../IO.scala`,
cats-core 2.13.0 sources (`cats/FlatMap.scala`, `cats/SemigroupalArityFunctions.scala`,
`cats/syntax/TupleSemigroupalSyntax.scala`), own Lean, Scala difftest, kernel and smoke runs.

## Source facts

- `AtomicCell[F].of(init)` = `F match { case f: Async[F] => async(init); case _ => concurrent(init) }`
  (`AC:133-139`). With `F = IO` it is always `AsyncImpl` (`@volatile var cell` + `Mutex`).
  `ConcurrentImpl` (`Ref` + `Mutex`) runs only for a `Concurrent` that is not `Async`;
  `AtomicCell.concurrent` is `private[effect]`, reachable from the difftest (package `cats.effect`).
- `empty` = `of(M.empty)` (`AC:148-149`); the two `private[std]` deprecated overloads delegate.
- `concurrent` = `(Ref.of(init), Mutex.apply).mapN(...)`: cats `mapN` = `Semigroupal.map2` =
  `F.map(F.product(fa, fb)) { case (a, b) => f(a, b) }`, and `product` is `FlatMap#product`
  (`flatMap(fa)(a => map(fb)(b => (a, b)))`); the `IO` instance does not override `product`.
- `CommonImpl` (`AC:173-187`) derives `modify` and the three `eval*` variants from `evalModify`;
  `update`, `getAndUpdate`, `updateAndGet`, `getAndSet` are the defaults of the abstract class
  (`AC:73-112`) and call `modify`. So every write except `set` goes through `evalModify`.
- `ConcurrentImpl.evalModify`: `lock.surround(ref.get.flatMap(f).flatMap { case (a, b) =>
  ref.set(a).as(b) })` (one more `map` step than `AsyncImpl`, which writes and returns `b` in one
  `F.delay`). `get` takes no lock in both (`AC:24-28` says so: "all operations except `get` may
  semantically block").
- `Mutex.apply` has one implementation at v3.7.1 (`LockQueue`); the mirror reuses
  `Model/Mutex.lean` (`Mutex.lockUseIO`). The lock is not reentrant (`Mutex.scala:41-42`): an
  operation on the same cell inside an `eval*` effect deadlocks (difftest `ac-reentrant-*`:
  `blocked` on both sides).
- `DefaultedAtomicCell` and `AtomicCellOptionOps` (`AC:242-328`) are not in batch 7.3 (rows stay
  `todo`).

## Codec namespaces at or above 100 (decision 68 check)

- The codec stores the namespace as a `Val.nat` field of the closure value (`cloVal ns tag fs`),
  so there is no bound at 100. Checked: `AL` (110) closures decode (`AL.ofId?`), and the difftest
  dispatch (`libClo?`, `.acell`) runs them; 36 fixed and 300 generated cases agree.
- The error-code scheme `code = ns * 100000 + k` gives `11000001` (`wrongErr`, battery variants
  only), `11100001` (harness ill-typed, fatal), `11300001` (`bErr`, behaviour raise). None occurs
  in a difftest run of Cats Effect (variant 0), so `userCodeV?` and `drive.py` `LIB_EXNS` need no
  entry. AtomicCell itself raises no library exception.

## Codec size: nested closure references double (performance)

- The first difftest run took 0.42 s per case on the Lean side (Scala: 0.005 s). gdb stack samples
  (perf is not permitted; `ptrace_scope = 1`, so run the binary under gdb and send SIGINT):
  `Codec.bitsLE` / `readLE` on big numbers (quadratic decode).
- Cause: each nested `.fn id` field doubles the code size. `update(f)` nested
  `Bracket(useOut(modBody(pureK(updK(dt)))))`: 659 → 1375 → 2807 → 5706 → 11480 → 23427 bits.
- Fixes (no meaning change): the cell object holds the mutex's queue cell `.ref q`, not a
  reference to the mutex object (`cellOf?` rebuilds `Mutex.mutexId q`); the difftest closure of a
  pure user function (`acPureFn`) captures no environment (the function number is in the node);
  the template records results with `map fn1`, not `bind`, so the environment that `eval*`
  closures capture stays small. 40 `update`s: 20 s → 1.9 s.

## Difftest (format v2 ops `ac*`)

- 13 JSON ops on 5 `Prog` constructors (`acOf k v`, `acEmpty`, `acGet`, `acVal i`, `acFn i`,
  `acEval i`; `i` = the mirror's operation index). Scala: `Prog.AcOf/AcEmpty/AcGet/AcVal/AcFn/AcEval`
  in `Interp.scala`; `acEmpty` uses a harness `Monoid[Val]` (`empty = VNat(0)`).
- Template `tpl_ac` with its own RNG (`p_ac` 0.08, names 110000): a cell (`acOf` k 0/1 or `acEmpty`
  35 %), 0-3 fibers with 2-5 random ops each, the parent's ops, cedes, cancels, joins, a final
  `get`; effects cede, sleep, read the cell, raise, cancel themselves, rarely never end or run an
  op on the same cell (deadlock); `onCancel` finalizers, masked effects.
- First full run of 300 cases: 300 agree (no model bug found).
- Fixed cases `difftest/cases/atomiccell.jsonl` (36; `gen_atomiccell.py`): 36 agree.

## Statements (all `open`)

- `acSeqSpec`, `acExclusive`, `acNoLostUpdate`, `acTwin` (`Props/Phase7/AtomicCell.lean`).
- Kernel facts (`TwinChecks`): satisfiability witnesses; the decision 63 battery (46 variants, each
  breaks `acSeqSpec`); `acExclusive` broken by variant 100 (no lock) with one `preempt` at step 23;
  `acNoLostUpdate` broken by an `update` that drops its write.
- Battery kernel cost: about 5 s and 2.6-5.3 GB per row; three modules of 14-16 rows take 1.2 to
  3.6 min each (machine under load).
- Smoke `acsmoke 100`: v0 0 violations (4 statements); variant 100 breaks `acExclusive` 19/100; all
  meaningful variants break in samples; the never-breaking ones are the meaningless rows.
- Witness costs: 11-op script > 6 GB, > 3 min (dropped); `AtomicCellWitness` 3:17, 3.1 GB;
  `AtomicCellWitnessConc` 2:49, 6.1 GB. `refine ⟨…⟩ <;> decide +kernel` over 12 runs: heartbeat
  timeout (200000); one theorem per run works.
- `pkill -f <pattern>` killed the calling shell (the pattern was in its own command line): stop
  processes by PID.

## Self-test budget (selftest.py) and the final generator

- With `p_ac` 0.08, `selftest.py` failed twice: (1) "blocked + fuel outcomes 25.0 % < 25 %"
  (`origin/main` is at 24.83 %): case `g20261110-226` had a same-cell op inside an effect (the
  documented deadlock) in an unjoined fiber; the parent's later `acUpdate` waited for the held lock,
  so the root was `blocked`; (2) time 65-75 s > 60 s (`origin/main`: 39-48 s): the self-test shrinks
  the largest mock mismatch of its sample (`g20261110-68`, 218 nodes with an AtomicCell part; the
  shrink took 37 s).
- Final generator: an effect never runs `never` or an op on the same cell (that branch is a `cede`;
  the fixed cases `ac-reentrant-*`, `ac-get-unlocked-*` cover both shapes); `p_ac` 0.02; no
  AtomicCell part after a program of more than 100 nodes (about 8 % of cases). Self-test: 42 s,
  24.8 %, the same as `origin/main`.
- The first 168,000-case run (seeds 111-113, 168,000 agree, every op at least 52,322) used the
  generator before these changes. The final run uses seeds 121-123 and `--boost tpl_ac=50`.
- Final run (final generator and harness; seeds 121-123, 4 processes, `--boost tpl_ac=50`):
  184,002 of 184,002 agree, 0 mismatches; per op (total; seeds 121/122/123): acOf 97,020;
  acEmpty 51,894 (17,281/17,414/17,199); acGet 148,914; acSet 62,907; acGetAndSet 66,198;
  acModify 69,448; acUpdate 69,442; acGetAndUpdate 66,290; acUpdateAndGet 66,289; acEvalModify
  82,854; acEvalUpdate 83,066; acEvalGetAndUpdate 69,694; acEvalUpdateAndGet 69,506.
- Merge of `origin/main` (decision 69 fixes): kernel-heavy battery/witness modules now go to lean_lib
  `HeavyProofs` (per-constant axiom check, leanchecker replay, paranoid export). The five
  AtomicCell kernel modules moved there from `TwinChecks`.

