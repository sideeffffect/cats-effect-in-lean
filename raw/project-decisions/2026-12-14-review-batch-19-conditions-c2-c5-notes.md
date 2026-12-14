# Review batch 19, conditions C2-C5: what track M did (2026-12-14)

Source: own work in batch 7.4, track M (decision 71). Review: `review/2026-12-14-review-batch-19.md`.

## C2 (`std.AtomicCell.implTwin`)

- Companions named in the registry note of `std.AtomicCell.implTwin` and in the table of
  `Proofs/Phase7/AtomicCellWitness.lean`: `acSeqSpec` (battery, both implementations),
  `acNoLostUpdate`, `acExclusive`.
- New one-sided variants in `Std/AtomicCell.lean`: `oneSided + v` (`oneSided = 200`) applies variant
  `v` to `ConcurrentImpl` (`k = 1`) only. `opIO` maps the cell variant `v0 >= 200` to `v0 - 200` for
  `k = 1` and to `0` for `k = 0`. Variants below 200 are unchanged.
- Kernel refutation `AtomicCellTwin.twin_oneSided : ¬ acTwinV (oneSided + vcode 0 2)`
  (`ConcurrentImpl.get` drops, answers `()`). Input: `u0`, `of(5)`, no fiber, no act (the root reads
  the cell, then `evalUpdate(id)`). `AsyncImpl` side: one run halts `Succeeded(5)`. `ConcurrentImpl`
  side: a closed-state certificate (`Proofs/Lemmas/CertP.lean`, generator
  `tools/CertGen/AtomicCellTwin.lean`, data `Proofs/Phase7/AtomicCellTwinCert.lean`): 559 states,
  tree depth 33; every observation has summary `Succeeded(())`. So no halt of the `ConcurrentImpl`
  side is `Succeeded(5)`.
- Choice of variant: the review's example (`ConcurrentImpl.set` drops, a `set(7)` fiber and a join)
  has 4,154 states (generator run, same tool); the one-fiber `get` drop has 559. Both are one-sided
  wrong functions; the smaller one was used.
- Generator run: compile `tools/CertGen/Gen.lean` with
  `lake env lean -o <dir>/CertGen/Gen.olean tools/CertGen/Gen.lean`, then
  `lake env bash -c "LEAN_PATH=\$LEAN_PATH:<dir> lean --run tools/CertGen/AtomicCellTwin.lean"`
  (about 14 s).

## C3 (CE-0100)

- `bugs/CE-0100.yaml` `lean.ordinary_inputs`: "the model can express it" now says that the mirror
  can (difftest cases `hsD-*` run it), and the registered harness cannot (it joins every fiber
  before the use body ends; the late ops run on the root after the close).
- Control of scenario D committed: `reproducers/CE-0100/ControlD.scala` (scala-cli, Scala 3.3.7,
  cats-effect 3.7.1, default runtime). It copies `NonEmptyHotswap.apply` (v3.7.1, `NH:88-153`)
  with one change in `get`: `semaphore.release *> raise(...)` on a finalized state. The copy
  returns its own trait `Hs` because `NonEmptyHotswap` is a sealed trait. Result 2026-12-14:
  original hangs in 39/40 runs, fixed copy in 0/40 runs.
- Gotchas: scala-cli with the Bloop server timed out under load ("Future timed out after
  [30 seconds]"); `--server=false` works. Scala 2.13 rejects the copy too (sealed trait).

## C4 (difftest)

- `difftest/cases/gen_hotswap.py` appends 19 cases to `track_h_hotswap.jsonl`:
  `hsD-g20261110-378` (the self-test case where scenario D was found, rebuilt with the old
  `tpl_hs` rule `hs_ce = true`), and 18 hand cases `hsD<ay><n>`: `hsUse` kind 0, a fiber started
  in the body with `get`, not joined, auto-yield thresholds 2-7, three pick lists.
- Scala v3.7.1: 16 of 19 end `blocked` (the scenario D window: a preemption between
  `semaphore.acquire` and `state.get`); the 3 cases with threshold 6 end `Succeeded`.
  `drive.py check` with `lake exe cediff`: 70 of 70 agree.
- The first 51 lines are pinned: a regeneration with the current `gen.py` gives different
  generated cases (track A appended an `AtomicCell` part, changing the program of `g9100-14`),
  so the script keeps the existing 51 lines and appends the hand part.
- Note N1 of the review: `ci.yml` line of the Lean decoder job had `> /dev/null` before the last
  file; moved to the end (same files checked).

## C5 (text)

- `wiki/cats-effect/hotswap-model.md`: priority of CE-0100 now medium, with the reason.
- `std.Hotswap.swapOrder` registry note: one reason for each hypothesis, companion `seqSpec`.
  The pure-acquire hypothesis narrows the statement; it is not known to be needed for its truth.
