# Phase 8 batch 8.3, track R: search repair (2026-12-14)

Source: own work of track R (decision 76) on the conditions C2 and C3 of review batch 22. Tool outputs: [track R logs](2026-12-14-phase8-track-r-logs.md). Do not edit.

## Fixes

- **C3 (schedules).** `sched` in `bracketsmoke`, `latchsmoke`, `memosmoke`, `supsmoke`, `hssmoke`, `ressmoke`, `mrsmoke`: `preempt` when `(x / 65536) % 4 == 0` (bits 16 and 17 of the LCG state), else `pick ((x / 262144) % k)` (bits 18 and up). Old: `x % 4 == 0` and `(x / 4) % k`.
- Each of the 7 tools now starts with `schedCheck 5000`: the number of distinct preemption patterns in the first 12 choices over seeds 0..4999 (4096 possible) and the number of seeds with no preemption in those 12 choices. The tool exits 3 ("FOUND: weak schedule draw") if the patterns are fewer than 500 or no seed is free of preemption.
- New draw (tool output): `bracketsmoke` 1278 patterns, 145 seeds with no preemption; `latchsmoke`/`supsmoke`/`hssmoke` 1365, 170; `memosmoke` 1355, 154; `ressmoke` 1382, 184; `mrsmoke` 1343, 173. Expected with an exact 1/4: about 0.75^12 × 5000 = 158 seeds with no preemption.
- Python replay (`python3 -I`, no project code) of the old and new draw for the seed formulas of `bracketsmoke` (`+ 99`), `latchsmoke`/`supsmoke`/`hssmoke` (`+ 7`), `memosmoke` (`+ 12345`): old 4 patterns and 0 seeds with no preemption (all three); new 1278/145, 1365/170, 1355/154 (the same as the tools print).
- **C2 (`bracketsmoke` inputs).** `inp` reads `(r / 65536) % m` for `g`, the acquire, `use`/`fa` and `rel`/`fin`. The tool now prints, in every mode, the distinct inputs drawn, the runs and distinct inputs per acquire for `g = 0`, and for `g = 1`; it exits 3 if an acquire program is never drawn.
- Same defect class, not named by the review: `latchsmoke` `inp` (`k`, list lengths `lx`, `ly`, programs, cancel flags) and `supsmoke` `inp` (`aw`, `r`, `cv`, `k`, programs, parents, `b`, map order) took low bits in a row (for example `lx = x % 4` then `ly = next(x) % 4`: `ly` is a function of `lx`). Both now read `x / 65536`. `hssmoke` inputs read `x / 16` (bits 4 and up); not changed. `ressmoke`/`mrsmoke` inputs read `x / 8`; not changed.
- New `supsmoke` mode `find`: prints each seed where v3.7.1 violates statement 1 or 2, with the input and the failing part.

## Reruns (new seeds, bounds of the last search or as stated)

| Tool | Command | Result |
|---|---|---|
| bracketsmoke | `200000 11000000 nopoll` | 847 of 847 inputs drawn; per acquire 0..5: runs 16664, 16682, 16677, 16648, 16662, 16675, distinct 121 each; `g = 1`: 99,992 runs, 121 inputs; all 200,000 done; 0 violations; wrong functions break 3,221 of 20,000 checked |
| bracketsmoke | `100000 11500000 bodypoll` | 924 of 924 inputs; 132 per acquire; 77 of 77 inputs with a `poll` in the body; 0 violations; 1,552 breaks |
| latchsmoke | `15000 11000000` (half the 30,000 of batch 8.1, with wrong functions) | 0 violations, 0 hypothesis failures; CDL 5,732 blocked, CB 825 canceled-removal runs; all wrong functions break |
| memosmoke | `40000 11000000 150`, `20000 11500000 400` | 0 violations, counter ≤ 1; stuck only CE-0030 `fa`s (canceled, cede-canceled, unc-canceled); fixed twin never stuck; `get := fa` breaks every run |
| supsmoke | `6000 11000000 v0` | statement 2: **13 violations**; statements 1, 3–7: 0; 0 hypothesis failures; 4,903 done, 755 blocked (old schedules: 0 violations, 335 blocked) |
| supsmoke | `200 11000000` (variants) | v3.7.1 statement 2: 1; every variant breaks its statements |
| hssmoke | `400 11000000 v0` | 0 violations of the open entries; statement 4 = CE-0100 in 34 runs |
| ressmoke | `20000 11000000 1000 3` | 242 of 242 inputs; 0 violations; wrong use 1,211, wrong flatMap 1,044 of 2,000; part 3: 163 premise true, all hold, 19 inconclusive; over-masking breaks 163 |
| mrsmoke | `30000 11000000` | seqSpec 25,902 in the domain, 0 violations, wrong 4,204 of 5,169; noLostUpdate 0 violations; **variant 150 breaks 625 of 30,000** (old: 51) |

## Finding: `std.Supervisor.closedNoRun` violated in the restart case (statement defect, not a library bug)

- 13 of 6000 runs (seeds in the log). Every one: `r = true` (`checkRestart = Some(_ => true)`), part 1 of the statement ("a child whose `supervise` raised never started its user code"), the violating child `j` has `ps[j] = 1` (supervised by child 0 after its user code), and child 0 has `runs ≥ 2` (it restarted).
- Trace of seed 11000055 (`aw = false`, `r = true`, `cv = 1`, `ps = [0, 0, 1]`), first state of each change: child 0 user code done (state 122); `doneR` true (257); child 2 starts its user code (268) and ends with status 2 (300); child 0 restarts (391, runs 2); the second `supervise(child 2)` raises (433, `rejected 2 = 1`); `runs 2` stays 1.
- Cause: `SV:194-221`: a restart runs all of `fa` again. In the harness, `fa` of child 0 contains `supervise(child 2)`. So with restart, child 2 is supervised once per run of child 0, and the cells `runs 2` and `rejected 2` count different calls. The call that raised started nothing. Cats Effect keeps its promise ("Trying to start an effect with this method on an already finalized supervisor results in an error"); the statement identifies a child by its index, which is not one call under restart.
- The restart decision of the first run of child 0 read `doneR = false` before state 257 (the new run starts at 391 because the scheduler delays it); not observed directly (the trace shows the cells only).
- The old schedules (every fourth step a preemption) never reached it in 6000 runs: the restart must come late, right at the close.
- Decision R1 (track R): no bug record, no refutation theorem (a `_refuted` theorem means a library bug by the project rules, and the property is false for a reason in the harness). The entry stays `open`; the registry note records the defect. Statement 3 (`supRunsOnce`) already excludes restart for this reason.
- Proposal for review (not done by track R): restate statement 2 with per-call identity, for example a flag cell per `(j, n)` where `n` is the run number of the parent, or a statement "after the first `IllegalStateException` of `supervise(child j)`, no later call of `supervise(child j)` starts its user code". The second form is not enough: a call accepted before the close can start its user code after a later call raised (the cancel can come late), which Cats Effect allows.

## Other observations

- `mrsmoke` variant 150 rate went from 51 to 625 of 30,000 with the repaired schedules: the old schedules were the cause of the weak rate (review batch 22 said "likely symptom").
- `supsmoke` blocked runs went from 335 to 755 of 6000: the new schedules reach more interleavings.
- Gotcha: `hssmoke` is slow (400 runs `v0`: 1815 s; the full variant battery: about 21 sets).
