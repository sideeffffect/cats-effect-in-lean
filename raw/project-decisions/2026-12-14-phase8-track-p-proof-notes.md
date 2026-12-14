# Phase 8 batch 8.2, track P: proof of `std.Queue.Synchronous.tryHandoff` (2026-12-14)

Own notes of track P (agent notes, source for wiki/methodology/phase8-proofs.md and
wiki/lean/kernel-evaluation.md). Ranking: raw/project-decisions/2026-12-14-phase8-track-p-ranking.md.

## Result

- `Proofs.Phase8.SyncHandoff.syncHandoff_proven : Props.Phase7.Queue.syncHandoff`. Type is exactly
  the registered property. `#print axioms`: propext, Classical.choice, Quot.sound.
- Build: SyncHandoffA 31 s, SyncHandoffB 34 s, SyncHandoff 36 s total; peak about 1.8 GB. Not heavy.
- Run A (`handoffRoot x`): 65 scheduler steps with schedule `[]`, state A65 halted.
  Run B (`handoffOfferRoot x`): 75 steps, state B75 halted. Only the last state is halted.

## Method

1. Printer `scripts/sync_handoff/Gen.lean` runs the model with marker `x = Val.nat 987654321` and
   prints each state. The marker becomes `x`. Every decodable closure id >= 10^6 becomes
   `2 * valToNat (V) + 1` (lib) or `2 * valToNat (V)` (user), V the captured value with `x` free.
2. `scripts/sync_handoff/build.py` writes defs `A0..A65`, `B0..B75`, one theorem per step
   `runSchedStateP ... 1 [] (A k x) = A (k+1) x` (closed `by step_norm`), the chain, the obs lemma.
3. `step_norm` (Proofs/Phase8/SyncHandoffTactic.lean):
   - replaces `henv` by a local `E` with hypotheses `hAll n : E.callV n = henv.callV n` and
     `hLib c : E.callV (2 * valToNat c + 1) = henvAt c` (`henv_callV_lib`, by funext + simp over the
     codec roundtrip `cloOfId_libFn`);
   - evaluates with `Kernel.whnf`, which stops at `E.callV id`; rewrites the call with hLib (symbolic id)
     or hAll (literal id); repeats;
   - search guided by the expected state; `Kernel.isDefEq` on the E version only;
   - builds the proof term over E, then applies it to `henv`, `fun _ => rfl`, `henv_callV_lib`;
   - the kernel checks the last `Eq.refl`.
4. Fuel: lemma `obs_of_chain`. With schedule `[]` the listed states are the only reachable ones for
   every fuel (`CertP.run_halted` for fuel past the end), and only the last is halted, so
   `obs = some o` forces `o` to come from the last state.

## Kernel facts found

- The kernel turns off GMP acceleration of Nat when a term has free variables. A comparison
  `syncObjId (List.length ((fun _ => []) x)) = 2357796308303413385` ran to 14 GB and was killed.
  The same with `syncObjId 0` checked in 1.5 s. Fix: print ids symbolically (step 1), so the kernel
  compares them by structure.
- A generic one-step lemma with a free continuation made the kernel branch on a symbolic result
  (14 GB in 1:43). Abandoned for the fixed-state chain.
- Meta-level `whnf` was too slow (heartbeat timeout even on concrete steps). Kernel whnf plus a
  guided search works.
- Full kernel normalization re-evaluates shared subterms (exponential). Guided search avoids it.
- `isDefEq` with `henv` unfolded explodes; keep the env abstract (`E`) until the very end.
- The hLib type must be the exact type of `henv_callV_lib` with henv replaced by E; a hand-built
  type with other instance terms made the kernel unfold henv.
- 65 theorems elaborated in parallel used 14 GB: `set_option Elab.async false` keeps it at 1.8 GB.

## Real-library check

`spikes/sync-handoff/HandoffCheck.scala`. A FIFO executor (always the oldest ready task), the same
schedule as difftest replay mode with no choices. 225 element values plus null.

- v3.7.1: `FIFO A: 225/225`, `FIFO B: 225/225`, null A true, B true, `CHECK OK syncHandoff`.
- series/3.x snapshot 3.7.1-89-de84c01: same output, `CHECK OK syncHandoff`.
- Informational, random TestControl seeds 1..2000 (not covered by the statement): A 998/2000,
  B 998/2000 hand over; in the others the try* fiber ran before the partner registered.
- `TestControl.executeEmbed` without a seed is NOT FIFO: TestContext picks a random seed. The
  first version of the check deadlocked (NonTerminationException) for that reason.

## Rank 2 (`std.Mutex.lock.seqSpec`)

Not started. The fixed-run method needs one closed run; seqSpec quantifies over scripts of any
length and over all schedules. Missing: a single-fiber schedule lemma and a per-op invariant of the
Mutex state over a WaitingCell table of any length.
