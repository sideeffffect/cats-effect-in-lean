# Phase 8 batch 8.4, track S: review batch 23 C2 and C3, `hssmoke` draw (2026-12-15)

Source: own work of track S (decision 78). Tool outputs: [track S logs](2026-12-15-phase8-track-s-logs.md). Do not edit.

## C2: `std.Supervisor.closedNoRun` restated with one key per `supervise` call

- **Old statement** (now `supClosedNoRunIdxV`, kept in `Props/Phase7/Supervisor.lean`, not registered): on `run`, for every `j`: `rejected s j = 1 → runs s j = 0`, and part 2. The cells are per child index. Under restart (`r = true`) a parent's `fa` runs again and calls `supervise(child j)` a second time, so the cells count two calls. False in the model for a harness reason (track R, 13 runs).
- **New statement** (`supClosedNoRunV`, registered as `supClosedNoRun`): on `runK` (keyed program `progK`), for every `n` and `j`: `rejectedC s n = 1 → runsC s n = 0`, and part 2 unchanged (`rejected s j = 1` for a late child at a `Succeeded(())` end). Quantifiers: `u`, `ho`, `aw`, `r` (both values), `cv`, `ws`, `ps`, `b`, `fuel`, `cs`. Hypotheses: `IsOrder ho`, `cv ≤ 1`, `AllWF` (the same as before). No new hypothesis.
- **Keyed mode.** Before each `supervise(child j)`, the harness runs `tick` (one user call, so atomic): the call number `n` = length of `Ref` 5; append `0` to `Ref` 5 and `Ref` 6. Then `supervise` with source `srcK s j n`. The child of `srcK s j n` is `childIOK s j n`; its `enterK j n` adds 1 to `Ref` 5 at `n` (and does what `enter j` does); a rejection runs `flagK j n` (sets `Ref` 6 at `n` and `Ref` 3 at `j`). A restart reruns the same source, so it counts under the same `n` (review 23: "Restarts of an accepted call count under the same key"). A rerun of the parent's `fa` makes new calls with new keys.
- **Why a separate mode.** The keyed constructors have new tags (22–35, namespace 82). `prog` never builds them, so the runs of the other 6 statements, their kernel proofs and their meaning do not change. Only `HLam.call`, `ofFields`, `toVal` and `ioOf` gain match arms.
- **Kernel** (`Proofs/Phase7/SupervisorWitness.lean`, 4:50, 2.5 GB): `closedNoRun_sat` (one late call: done `Succeeded(())`, `rejectedC 0 = 1`, `runsC 0 = 0`, `rejected 0 = 1`); `closedNoRun_sat_accepted` (an accepted root child: `rejectedC 0 = 0`, `runsC 0 = 1`; so `runsC` counts starts and part 1 is not vacuous); `closedNoRun_v9 : ¬ supClosedNoRunV 9` (variant 9, `add` ignores the close: part 2 fails on the keyed run). `SupervisorRestartWitness` (TwinChecks) rebuilt: 2:05, 5.0 GB, unchanged.
- **Smoke.** `supsmoke` checks part 1 in every state of its own `progK` run (same input and schedule as the statement-1 run) and part 2 at the end. `supsmoke 6000 11000000 v0`: 0 violations of all 7 statements, 0 hypothesis failures, 4,903 done, 755 blocked. For the record, the old form fails in 13 plain runs and 13 keyed runs. `supsmoke 1 <seed> find` on each of the 13 track R seeds: keyed part 1 holds; old form fails (same states as track R, for example 433 for seed 11000055).
- No refutation, no bug record. Status `open`. It counts as HOLLOW until the next review judges the new statement.
- Not done: N7 (`supNoLeak` shares the status cell of child `j` between calls). The keyed mode can serve it later.

## C3: `dispsmoke` draws

- All input values (`par`, `aw`, `n`, `k`, programs, submitters, modes, cancels, worker choices, `b`, `c`, map order) read `(x / 65536) % m`. Schedule: `y = x / 65536`; `preempt` if `y % 6 == 0`, else `pick ((y / 6) % 4)`. Old: `x % m`, `x % 6 == 0`, `(x / 7) % 4`.
- Seed multiplier in `mk`: 2654435761 (old 7919). With 7919, bit 16 of the first draw was nearly constant over 40 consecutive seeds (`dispsmoke 40 0 v0` with 7919: `runsOnce` drew only `seq`, and the check exited 3; a Python replay of the first 4 bits gave 8 of 16 patterns over 40 seeds). Over 1000 seeds both multipliers cover all 16 patterns of the first 4 bits.
- Coverage check printed first; exit 3 if a `(par, aw, n)` triple that a statement can draw is missing, or `schedCheck 5000` gives fewer than 500 patterns, no seed without preemption, or no two preemptions in a row. New exit 1 if v3.7.1 violates an open statement (1, 4–8), a twin 31/32 violates its statement, or a hypothesis fails.
- `dispsmoke 1000 13000000 v0` (34 min): all triples drawn for every statement; 781 patterns, 575 seeds with no preemption (about 561 expected for 1/6), 1188 with two in a row (old: 127 patterns, 0 in a row). Open entries: 0 violations (runsOnce, closedRejects, seqFifo, cancels, noDeadlock, cancelStops), 0 hypothesis failures. Refuted: `awaitDrains` 415 (CE-0091), `noLostSubmission` 407 (CE-0090); twins 31 and 32: 0.
- `dispsmoke 100 13000000` (variants, 9 min): every wrong variant breaks its statement (for example `runsOnce` v4 25, v12 21; `cancelStops` v5 49, v7 49) except `closedRejects` v15 (0; its runs block, as in Phase 7; the kernel breaks it).
- No violation of an open entry: no bug candidate, no bug record (CE-0142..CE-0149 unused).

## `hssmoke` input draw

- Review 23 was right: `gen` read `x / 16`, so a user program (`% 8`) used bits 4–6 (period 128). Now `gen` reads `x / 65536` and the seed multiplier is 2654435761.
- New input check (printed; exit 3 if weak): over 3000 general inputs from the base: 3000 distinct 9-tuples of user programs (old: 128), 4 of 4 kinds, 64 of 64 `(as[0], bs[0])` pairs, 998 with 2 fiber scripts, 1500 with a cancel, 1999 with late ops.
- `hssmoke 400 13000000 v0` (29 min): 0 violations of the open entries, 0 hypothesis failures; statement 4 = CE-0100 in 15 runs.
- `hssmoke 200 13000000 var 11 19` (32 min): variant 11 breaks `leaseSafe` in 0 of 200 (still not detected); variant 19 breaks it in 1 of 200 (track R: 0 of 200). So the input draw was not the main reason: a missing lock in `get`/`getOpt` needs a narrow interleaving. The kernel battery breaks both (`leaseSafe_v11`, `leaseSafe_v19`).
