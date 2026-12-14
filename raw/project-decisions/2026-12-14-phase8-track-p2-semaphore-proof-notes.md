# Phase 8 batch 8.3, track P2: proof of `std.Semaphore.seqSpec` (2026-12-14)

Own notes of track P2, second entry (agent notes, source for wiki/methodology/phase8-proofs.md
and wiki/lean/kernel-evaluation.md). First entry: 2026-12-14-phase8-track-p2-mutex-proof-notes.md.

## Result

- `Proofs.Phase8.SemSeq.semSeqSpec_proven : Props.Phase7.Semaphore.semSeqSpec`. The type is exactly
  the registered property. `#print axioms`: propext, Classical.choice, Quot.sound.
- Build of `Proofs/Phase8/SemSeqSpec.lean`: 4:40 min, 2.5 GB (`--wfail`, no warning after the `exponentiation.threshold` fix below). Put in lean_lib `HeavyProofs` and
  `RegistryHeavy` (decision 69: the main CI job is close to its 60 min limit). The registry entry
  moved from `Registry.lean` to `RegistryHeavy.lean`.
- Real library: `spikes/sem-seq/SemSeqCheck.scala`, k in 0..2, all scripts of length 0..3 over 12
  ops (n in 0..2): 5655 runs. FIFO 5655/5655, TestControl 2 seeds 11310/11310, default runtime
  5655/5655, `CHECK OK semSeqSpec`. Same on v3.7.1 and on series/3.x `3.7.1-89-de84c01`.

## Proof structure

- Same scheme as the Mutex proof: `SingleFiber.outcomes_of_good`, boundary families, segments by
  `sym_run`.
- Boundary family `bndS p rest ds out`: semaphore `Ref` = `State(p, Q())`. A sequential run never
  has a waiter at a boundary: an `acquireN` without enough permits blocks the only fiber for ever.
- 14 segments: init, empty, acq 0, acq (m+1) with `m + 1 ≤ p`, acq (m+1) with `¬ m + 1 ≤ p`
  (blocked), rel 0, rel (m+1), tryAcq 0, tryAcq (m+1) both branches, avail, count, permit with
  `1 ≤ p` (end permits `p - 1 + 1`), permit with `¬ 1 ≤ p` (blocked).
- The argument `n` is split into `0` and `m + 1`: `m + 1 == 0` reduces by the kernel; `m + 1 ≤ p`
  does not, so the segment takes it as a hypothesis.
- Boundary predicate: `semSpec k ops = (out.reverse ++ (semSpec p rest).1, (semSpec p rest).2)`.

## Tactic changes for the Semaphore (in `SymRun.lean`)

- The model `if n ≤ permits` reaches the kernel as `Bool.rec … (decide (m + 1 ≤ p))`. New rule: a
  `decide P inst` (or a stuck `Decidable P` instance) with a hypothesis `h : P` / `h : ¬P` of the
  goal: rewrite `inst` to `isTrue h` / `isFalse h` with `Subsingleton.elim`.
- The trace entry held `(SOp.rel (m + 1)).tag` (free variable, so no literal step). New: a Nat term
  with a free variable whose Meta `whnfD` is a literal becomes that literal (two-step proof). The
  first version used the kernel whnf: it counted `ds.length + 575633280925833` in unary (killed at
  9.4 GB). Now: Meta `whnfD`, not for Nat arithmetic heads, not for terms with `valToNat` or a power
  (Meta whnf logged "exponent 476 exceeds the threshold 256", a warning under `--wfail`).
- With this change the segments are also faster (two Semaphore segments in 1.7 s).
- A segment hypothesis that only the tactic uses triggers the unused-variable linter: name it `_h`.
- The warning "exponent 476 exceeds the threshold 256" stayed after the `valToNat` guard: another
  Meta call (likely `isDefEq` against a hypothesis) unfolds codec terms. Fix: the tactic runs with
  `exponentiation.threshold` = 4096 (GMP evaluates `2 ^ 476` at once).
- `MutexSeqSpec.lean` with the final tactic: 3:02 min, 2.0 GB (before: 2:43 min).
