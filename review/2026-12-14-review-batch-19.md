# Review batch 19 (2026-12-14): Phase 7 batch 7.3 gate (tracks H and A)

Reviewer: independent agent. It did not write the code. It read the Lean source, both registries, the Props, the mirrors, the battery and witness modules, the kernel run files of track H, the run generator `tools/HsRuns/gen.py`, the difftest generator changes, `bugs/CE-0100.yaml`, the reproducer, the inventory diff, the raw notes, the wiki and the Scala source at `v3.7.1` (`~/Projects/cats-effect`, read only, HEAD not changed). It did not run a build, Lean, a test, sbt or a difftest. It ran only read-only `gh run list` / `gh run view` on this repository and `python3 scripts/check_wiki.py`.
Reviewed commit: `e9ee862` (`origin/main`; track H merged at `f1acdf6`, track A at `e9ee862`). Track H commits: `022a548`..`f1acdf6`. Track A commits: `450821c`..`e9ee862`.
Rubric: `AGENTS.md` section 5 (MIRROR, PROPERTY, SETTLED, wrong-function test; when unsure, the answer is no); decisions 39, 53, 58, 63, 68; the batch 7.2 gate report.
Abbreviations: `NH` = `std/shared/src/main/scala/cats/effect/std/NonEmptyHotswap.scala`, `HS` = `.../std/Hotswap.scala`, `AC` = `.../std/AtomicCell.scala`, all at `v3.7.1`.

## Summary

| # | Entry | Registry | Status | MIRROR | PROPERTY | SETTLED | Wrong function | Verdict |
|---|---|---|---|---|---|---|---|---|
| 1 | `std.Hotswap.releaseOnce` | heavy | open | yes | yes | open | battery (v4, v8 via 6) | FAITHFUL (statement) |
| 2 | `std.Hotswap.noLeak` | heavy | open | yes | yes | open | battery (v3 via 6) | FAITHFUL (statement) |
| 3 | `std.Hotswap.leaseSafe` | heavy | open | yes | yes | open | v11, v19 (kernel, direct) | FAITHFUL (statement) |
| 4 | `std.Hotswap.swapOrder` | heavy | open | yes | yes | open | companion `seqSpec` only | FAITHFUL (statement, low strength) |
| 5 | `std.Hotswap.seqSpec` | heavy | open | yes | yes | open | 18 battery rows (kernel) | FAITHFUL (statement) |
| 6 | `std.Hotswap.noDeadlock` | heavy | refuted (CE-0100) | yes | yes | yes | fixed twin 50 meets it | FAITHFUL |
| 7 | `std.AtomicCell.seqSpec` | light | open | yes | yes | open | 46 battery rows (kernel) | FAITHFUL (statement) |
| 8 | `std.AtomicCell.evalModify.exclusive` | light | open | yes | yes | open | v100 (kernel, direct) | FAITHFUL (statement) |
| 9 | `std.AtomicCell.noLostUpdate` | light | open | yes | yes | open | `update` drops (kernel, direct) | FAITHFUL (statement) |
| 10 | `std.AtomicCell.implTwin` | light | open | yes | yes | open | no kernel row; companion by reading | FAITHFUL (statement, low strength; C2) |

Proven / refuted / open: 0 / 1 / 9. Counted (FAITHFUL): 0 / 1 / 9.
Batteries: track H 20 of 20 rows (kernel); track A 46 of 46 rows (kernel), 6 rows meaningless with a reason.
Blockers: none. Conditions: C1–C5. Gate batch 7.3: **PASS, on condition C1** (CI). C2–C5 must be done before batch 7.4 ends.

---

## 1. Track H mirror (`Std/Hotswap.lean`)

- `NonEmptyHotswap.apply` (`NH:88-153`): `Resource.eval(Semaphore(Long.MaxValue)).flatMap(...)` is folded by hand to `Semaphore.newIO` then `bracketFullIO(mkAcq)(useK)(relK)` (`R:173-193`). `initialize` (`NH:95-103`): `uncancelable(poll => poll(initial.allocated).flatMap(initK))`; `initK` runs `exclusive.mapK(poll).onCancel(Resource.eval(fin)).surround(F.ref(...))` through `guardedSurroundIO`. Order and masks match.
- `finalize` (`NH:105-109`): `getAndSet` (one `Delay`, writes `none` = `Finalized`), then `exclSurroundIO s fin` or `Error iseFinalized`. Match.
- `exclusive` (`NH:114-116`): `exclRA` = `poll(acquireNIO s maxPermits)`, release `relMax`. Match.
- `swap` (`NH:121-129`): `uncancelable(poll => poll(next.allocated).flatMap(swapK))`; `swapK` → `guardedSurroundIO … (HD.swapFin …)`; `swapFin` decodes to `uncancelable(fmBody)` = `flatModify` (`Ref.scala:123-124`); `fmModify` writes the new state and returns `fin`, or on `Finalized` returns `fin *> raise("Cannot swap…")` (`NH:140-150`). Match.
- `get` (`NH:131-138`): `makeFull(poll => poll(acquire) *> state.get.flatMap {…})(_ => release)` = `getAcq`/`getThen`/`getSel`/`getPair`; `raise` is an `Error` node (difftest finding, `22b50f2`). Match. CE-0100 is visible in the mirror: `getSel` on `none` gives `Error` and no release is registered.
- `getOpt` (`NH:172-178`): `applyFull(poll => poll(hs.get.allocatedCase).flatMap(optSel))`; `optSel` runs `fin(Succeeded)` for `None` and returns `_ => F.unit`. Match. `clear` = `swap(Resource.pure(none))` (`NH:180`). Match.
- Deprecated `Hotswap` (`HS:98-119`): `create` = `empty.map(...)` (kind 2), `apply` = `create.evalMap(h => h.swap(initial).tupleLeft(h))` (kind 3, `useK`); `Hotswap#swap` = `nes.swap(next.map(_.some)) *> get.use(_.get.pure[F])` (`hswapIO`, `thenGet`, `optGet` throws `NoSuchElementException` in the lambda). Match.
- Variants 1–20, 50 are guarded by `v`; `objV` keeps factory variants out of the methods. `v = 0` is the Scala code.

MIRROR: yes for all six entries.

## 2. Track H statements (`Props/Phase7/Hotswap.lean`)

Harness: four factory kinds; user `as`, `rels`, `bs` (decision 58: no handle, `WellFormed`); fiber scripts of `swap`, `get.use`, `getOpt.use`, `clear`; cancels; late ops after the close; every `PChoice` schedule and fuel. The root joins every fiber before the `use` body ends (lesson of batch 7.2).

1. **`hsReleaseOnce`** (`:501-505`): every instance has at most one release, every state, all inputs. Promise `NH:62-64`. True by reading: each `fin` leaves the state through one atomic `flatModify`/`getAndSet`. Wrong function "never release" meets it; the companion `seqSpec` (and `noLeak`) rejects it. v4/v8 (double release) break it by reading; the kernel row is via statement 6. PROPERTY yes. **FAITHFUL (statement).**
2. **`hsNoLeak`** (`:508-514`): root done ⇒ every acquired instance released exactly once, with raising/canceled acquire, release and lease bodies. Promise `NH:27-30`, `:62-64`, `:69-70`. True by reading for in-scope use: acquire is polled and an instance exists only after `racqK`; a canceled swap releases `next` by `onCancel`; the CE-0100 shapes block, so the root is not done (vacuous, not false). PROPERTY yes. **FAITHFUL (statement).**
3. **`hsLeaseSafe`** (`:518-523`): no lease on a released instance (`900`), no release while a lease is open (`901`). Promise `NH:66-67`, `:75-77`. Kernel wrong functions v11, v19 (`lease_break_l`, runs `R_v11`, `R_v19`). Witness `leaseSafe_sat` (R_w3). PROPERTY yes. **FAITHFUL (statement).**
4. **`hsSwapOrder`** (`:541-545`): `as` pure, no `clear`, no cancels: no release in the body while no other instance is live (`902`). Promise: the diagram `NH:35-43`. The three hypotheses are not Scaladoc preconditions, but each removes a case that the diagram does not cover: `clear` releases with nothing live (`HS:81-87`); with kinds 1 and 2 a swap canceled while it waits for the lock releases its own `next` with nothing live (correct behaviour). No battery row breaks it directly; "never release" meets it. The companion `seqSpec` fixes the order `acq n`, then `rel old` for one fiber. Acceptable as a narrow statement; the registry note must say why each hypothesis is there and name the companion (C5). **FAITHFUL (statement, low strength).**
5. **`hsSeqSpec`** (`:549-555`): one script, pure user code, no late ops: `Succeeded(())` and log = `seqLog`. I checked `seqLog` (`:475-496`) against the Scala: lease value `nat i` (kind 0) or `Some`/`None` (kinds 1–3); `Hotswap#swap` returns the new `R`; `getOpt` on `None` gives `Right(None)`; `clear` logs `902` then `rel`; the close releases the current instance (phase 1, no `902`). Decision 63 success companion. Witness `seqSpec_sat` (R_w6, kind 2). **FAITHFUL (statement).**
6. **`hsNoDeadlock`** (`:527-537`), refuted: see section 3.

## 3. `hsNoDeadlock_refuted` and CE-0100

- Type `¬ hsNoDeadlock` (`HotswapBattery.lean`); registry `prop`/`thm`/`bug` match (`RegistryHeavy.lean`).
- Proof: `dead_break_h (v := 0) (by decide) ref_halt (by decide)`. `dead_break_h` (`HotswapCommon.lean`) instantiates the statement with `u`, kind 0, `P3` (all `IO.pure(())`), `fs = []`, `late = [get 0, swap 1]`, `allWF_P3`, `pure_P3`, fuel 900, FIFO. Every hypothesis is discharged; no hypothesis assumes the bug away.
- `ref_halt`: `R_ref.lean` reaches `S2` in two chunks of 70 micro-steps (`decide +kernel`), then `halt = some blocked`. Generator entry `'ref'` in `tools/HsRuns/gen.py:31` has the same input.
- Fixed twin 50 (`get`/`getOpt` give the permit back): `noDeadlock_twin50` (R_twin): `Succeeded(())` and the documented late results. Witness without the `get`: `noDeadlock_sat` (R_w4). Decision 39: met.
- The statement is the Scaladoc promise `NH:69-70` / `HS:69-70` (late `swap` raises and finalizes), `HS:83-86` (late `clear` raises). SETTLED yes. **FAITHFUL.**

## 4. Batteries (decision 63)

- **Track H** (`HotswapBattery.lean`): factory, `swap`, `get.use`, `clear`, `getOpt.use` × raises/hangs/drops/doubles = 20 rows. 18 break `hsSeqSpecV v` (`seq_break_h` on a halt ≠ `Succeeded(())`, `seq_break_l` on a log ≠ `seqLog`); v11, v19 break `hsLeaseSafeV`. Each is a kernel run (`R_v*`). Complete. Factory rows are checked on kind 0 only (decision 63 needs one input).
- **Track A** (`AtomicCellBattery{A,B,C}.lean`, table in `AtomicCellWitness.lean`): 11 operations + `of` + `empty` × 4 = 52; 6 meaningless with reasons (`get`/`set` doubles; `of`/`empty` drops and doubles). 46 rows break `acSeqSpecV (vcode i w)` through `breaks_of_seqBad` on a one-operation script (`AsyncImpl`, `of(5)` or `empty`), kernel. `v0_*`: v3.7.1 meets the spec on the same inputs. Complete.

## 5. Track A mirror (`Std/AtomicCell.lean`)

- `of` (`AC:133-139`): `k = 0` `AsyncImpl` (`Mutex.newIO` then `allocRef init`, `AC:156-161`, `:216`); `k = 1` `ConcurrentImpl` (`Ref.of` then `Mutex.newIO`, `mapN`, `AC:163-170`). `empty` = `of(M.empty)` (`AC:148-149`). Match.
- `get` (`AC:195-196`, `:218-221`): one `Delay`, no lock. `set` (`AC:198-199`, `:223-228`): `lock.surround(<write>)`. `evalModify` (`AC:201-207`, `:230-239`): `lock.surround(read.flatMap(f).flatMap(commit))`; `commit` is one `Delay` for `AsyncImpl` and `ref.set(a).as(b)` (`Delay` then `Map`) for `ConcurrentImpl`. Match, including the extra step of the twin.
- Derived operations (`AC:73-112`, `CommonImpl` `AC:176-186`): each Scala lambda is its own closure (`pureK`, `updK`, `gauK`, `uagK`, `constK`, `euK`, `egauK`, `euagK`); a pure user function is called inline, so a throw becomes an error of the `flatMap` (as in Scala). Match.

MIRROR: yes for all four entries.

## 6. Track A statements (`Props/Phase7/AtomicCell.lean`)

7. **`acSeqSpec`** (`:604-609`): one fiber, both `k`, both factories, every script in the `seqSpec` domain, every schedule and fuel: `Succeeded(final)` and the exact trace, one marker per effect (`AC:76-79` "run only once"). The domain leaves out self-canceling effects (they cancel the root; no sequential answer). PROPERTY yes. **FAITHFUL (statement).**
8. **`acExclusive`** (`:612-615`): all `UserOK` user code, fibers, cancels, schedules: `highest ≤ 1`. Promise `AC:24-28`. The counter is `Ref` 0, held only by the harness. `onCancel(exit)` runs before the lock release (inner finalizer first), so a canceled holder does not overlap the next one. Wrong function v100 (no lock): `excl_nolock`, `highest = 2` (kernel). Companions named: `seqSpec`, `noLostUpdate`. **FAITHFUL (statement).**
9. **`acNoLostUpdate`** (`:618-629`): `+1` uses (succeed, raise, self-cancel), readers, cancels, joins, `AllEnded`: `Succeeded(fin)` after the final `get` and `evalUpdate(id)` (lock free), `init + okJoined ≤ fin ≤ init + okOps`, joined outcomes match the behaviour, readers monotone in `[init, fin]`. A write canceled after `ref.set` (twin 1) counts in `okOps` but not in `okJoined`: the bounds allow it. Wrong function `update` drops: `nlu_update_drops` (kernel). **FAITHFUL (statement).**
10. **`acTwin`** (`:632-641`): see section 7.

## 7. Flag 4: `std.AtomicCell.implTwin` wrong-function test

- The statement is a twin property (source (a) of `AGENTS.md`): every halt of one implementation is a halt of the other with the same summary and trace, both directions, for all `UserOK` user code. It is meaningful: the two `commit` paths and the two factories differ in steps and heap order, so a divergence is possible in principle.
- Wrong functions that apply to both sides (every battery variant: `opIO` applies `v` to `k = 0` and `k = 1`) meet it. That is inherent in a twin statement. The battery is rejected by the companion `acSeqSpec` for both `k` (decision 63 item 2 is met by the statements together).
- A one-sided wrong function (for example `ConcurrentImpl.set` drops) breaks it by reading: with one fiber, `set(7)` then the final `get` gives 7 for `AsyncImpl` on every schedule and 5 for the broken side. There is no kernel evidence, because the negation needs all `(fuel', cs')` of the other side.
- Batch 7.2 accepted a vacuous wrong function when the companion is named in the registry note and in the battery table. Here the registry note names no companion, and the table says "none".
- Verdict: not HOLLOW. **FAITHFUL (statement, low strength)**, on condition C2.
- What closes the gap (C2): (a) name `acSeqSpec` (and `acNoLostUpdate`, `acExclusive`) as companions in the registry note and the table; (b) add a one-sided variant (`k = 1` only, for example `set` drops) and a kernel refutation `¬ acTwinV v`. Two ways: a lemma that a program with one fiber has the same run for every `PChoice` list (then `∀ cs'` reduces to fuel, and `runP_halted` fixes the halt), or a closed-state certificate of the other side as for the race law (`Proofs/Lemmas/CertP.lean`).
- The smoke result "`acTwin`: 100 of 100 FIFO samples equal" tests FIFO against FIFO only. It is weak evidence for the `∃ cs'` form. Not a gate item.

## 8. Flag 1: default mix of `tpl_hs` (`5e99668`, `difftest/py/gen.py`)

- Change: when `p_hs × weight < 1` (`hs_ce = false`), `tpl_hs` joins every fiber and skips the late CE-0100 shape. The RNG draw is made in both cases, so boosted runs give the same cases as before (3,012 sampled cases identical).
- The cases were not removed to get agreement. Both shapes agree (Scala v3.7.1 and the model both end `blocked`). They were removed from the default mix because they pushed the self-test bound on blocked + fuel outcomes to 25.0 % (`COV_MAX_STUCK = 0.25`, `difftest/py/selftest.py:35`, unchanged since `90249da`). The gate was not weakened.
- The 86,700-case final run used the boosted mix, which contains both shapes. The golden file `track_h_hotswap.jsonl` has the late CE-0100 shape (9 `blocked` cases), and CI checks it (`ci.yml:79`, `:119`).
- Loss: the CI self-test no longer generates an unjoined fiber with a `get` concurrent with the close (scenario D, found in self-test case `g20261110-378`), and no golden case has that shape.
- Verdict: **no violation** of the "do not delete a generator case" rule. Condition C4: add the scenario D shape as a fixed case.

## 9. Flag 2: CE-0100 scenario D has no kernel run

- Scenario D (a `get` that takes its permit before `getAndSet(Finalized)` and reads the state after it hangs the release) is the reason for priority medium. Its evidence is Scala only: 20/20 hangs on v3.7.1, `series/3.x`, `series/3.7.x`; the control "fixed copy 0/40" is a scratch check that is not in the repository. D is printed but is not part of the `REPRODUCED` condition (it depends on timing; correct choice).
- The registered statements cannot express D: the harness joins every fiber before the `use` body ends, and the late ops run on the root after the close. `bugs/CE-0100.yaml` `lean.ordinary_inputs` says "the model can express it". That is true of the mirror, not of the statements. Fix the text (C3).
- For the gate this does not matter: the refuted entry rests on the kernel run `ref` (scenario A) and the reproducer prints `REPRODUCED CE-0100` on v3.7.1 from scenarios A–C. D raises the priority; it does not change the refutation.
- Condition C3: correct the sentence; commit the 0/40 control (in `reproducers/CE-0100/` or a raw note); optional: add an unjoined-fiber script to the harness and a kernel run of D (one preemption between `acquire` and `state.get`).

## 10. Flag 3: `std.Hotswap.apply`, `std.Hotswap.create` excluded → modelled

- Old reason: "trivial: @deprecated binary-compatibility shim; the current API has its own row". It did not apply: `create` builds its own `swap` (`HS:109-113`, with `_.get`) and `get` (`getOpt`), and `apply` runs `swap(initial)` in `evalMap`. They are behaviour, not a shim. The exclusion was wrong.
- New rows (`inventory/inventory.csv`) name all six entries. The refuted entry `std.Hotswap.noDeadlock` names both rows, and its statement quantifies over kinds 2 (`create`) and 3 (`apply`), which the mirror models (`HL.useK`). A row is `modelled` through a proven or refuted entry (audit rule, batch 7.2 C3). The refuting run uses kind 0; the Scala reproducer scenario B shows the same bug on `Hotswap.create`. This is the registry precedent (one counterexample settles the entry for all its rows).
- Verdict: **justified.**

## 11. Flag 5: `scripts/check_heavy_proofs.sh` (note only)

- Track A did not finish the full script locally (2-hour limit). I did not run anything.
- Read-only `gh`: the scheduled heavy paranoid run `49146449818` on `968c2c2` is green on all 6 kernels; `968c2c2` contains track H (`f1acdf6`), so `HotswapBattery` and its runs are checked. Track A's heavy modules (`AtomicCellBattery{A,B,C}`, `AtomicCellWitness`, `AtomicCellWitnessConc`) are only in `e9ee862`. The CI run `49198772255` on `e9ee862` was queued at review time. → C1.

## 12. Flag 6: `bugs/CE-0100.yaml` quality

| Field | Assessment |
|---|---|
| `priority: medium` | justified by scenario D (a shutdown can hang with a concurrent `get`); scenarios A–C alone would be low (use after the scope). Evidence for D is Scala only (section 9). |
| `likelihood` | honest: separates D (common shutdown shape) from the misuse scenarios; gives the measured rates. |
| `maybe_intended` | honest: dedicated error paths show intent; names the maintainer's possible answer. |
| `duplicates` | queries with dates and results recorded; related issues/PRs (#3802, #3840, #3841, #3800, #2050, #4267) listed and checked as different. The D-specific words ("deadlock", "semaphore leak") are in the queries. |
| `output` | v3.7.1, `series/3.x` (snapshot `de84c01`, the head on 2026-11-30), `series/3.7.x` recorded. Dated 2026-11-30; re-run before any outside use. |
| `lean` | property, theorem, registry, run, fixed twin, ordinary inputs present; one wrong sentence (C3). |
| reproducer | last line `REPRODUCED CE-0100` from A, B, C; control C included; D printed only. |

Quality: good. Fixes: C3, and the wiki text (C5).

## Blockers

None.

## Conditions

- **C1** (gate): CI green on `e9ee862` (or a later commit that contains it), including the `heavy-proofs` jobs for the five track A modules. The orchestrator must confirm it before batch 7.4 or Phase 8 starts. Run `49198772255` was queued when this review was written.
- **C2** (`implTwin`): name the companions (`acSeqSpec`, `acNoLostUpdate`, `acExclusive`) in the registry note and in the `AtomicCellWitness.lean` table; add a one-sided variant (`k = 1` only) with a kernel refutation of `acTwinV`, through a one-fiber schedule-independence lemma or a closed-state certificate (section 7). The second part is needed before any proof of `implTwin`.
- **C3** (CE-0100): correct `lean.ordinary_inputs` ("the model can express it" → the mirror can; the registered harness cannot, because it joins every fiber before the close); commit the fixed-copy control (0/40) of scenario D. Optional: an unjoined-fiber harness script and a kernel run of D.
- **C4** (difftest): add the scenario D shape (unjoined fiber, `get.use` concurrent with the close; self-test case `g20261110-378`) to `difftest/cases/track_h_hotswap.jsonl` with its expected output, so CI still checks the shape that the default mix no longer generates.
- **C5** (text): `wiki/cats-effect/hotswap-model.md`, section CE-0100, still says "Priority low (use after the scope)"; the record says medium. Fix it. In the `std.Hotswap.swapOrder` registry note, give the reason for each hypothesis (no `clear`, no cancels, pure `as`) and name the companion `std.Hotswap.seqSpec`.

## Notes

- N1 (low): `.github/workflows/ci.yml:79` has `> /dev/null difftest/cases/track_h_hotswap.jsonl` (merge artifact). Bash still passes the file to `cediff`, so the check runs; move the redirection to the end.
- N2 (low): `fiberOk` (`Props/Phase7/Hotswap.lean:468-471`) accepts `NoSuchElementException` for every fiber op of kinds 2 and 3, not only `Hotswap#swap`. Only `optGet` throws it, so the effect is the same. The docstring says "see the wiki", but the wiki does not explain this case (`Hotswap#swap` with a concurrent `clear`: `get.use(_.get…)` sees `None`). Add one sentence to `hotswap-model.md`; consider a low-priority record for the deprecated API (the source comment `HS:110-111` says the API leaks on purpose).
- N3 (low): the track A battery runs on `AsyncImpl` with `of` only (`seqGood 0 0 0 …`, `v0_empty` for `empty`). `ConcurrentImpl` is covered by `seq_sat` and the difftest. Acceptable under decision 63 (one input).
- N4 (low): excluded AtomicCell rows (`of#2`, `empty#2` `private[std]` deprecated overloads; `async`, `concurrent` `private[effect]`): the reason "internal: private helper; modelled as part of its public caller" applies.
- N5: confidence 0.85. Sections 1, 5 and the truth of the open statements are by reading; kernel facts are by reading the theorem files and the run generator, not by a build.
