# Hotswap model, CE-0100, CE-0149

> Sources: Cats Effect v3.7.1 (`std/.../NonEmptyHotswap.scala:23-182`, `std/.../Hotswap.scala:22-120`, `kernel/.../Resource.scala:156-208`, `:388-416`, `:464-531`, `:550-552`, `:572-591`, `:826-944`, `std/.../Semaphore.scala:76`, `:103`, `kernel/jvm-native/.../SyncRef.scala:30-95`, `kernel/.../Ref.scala:123-124`); own Lean, difftest and scala-cli runs; `gh search` (read only), 2026-11-30
> Raw: [Review batch 35 notes](../../raw/project-decisions/2026-12-16-review-batch-35-notes.md); [Phase 8 track N10 notes](../../raw/project-decisions/2026-12-16-phase8-track-n10-notes.md); [Review batch 34 notes](../../raw/project-decisions/2026-12-16-review-batch-34-notes.md); [Phase 8 track N9 notes](../../raw/project-decisions/2026-12-16-phase8-track-n9-notes.md); [Track H notes](../../raw/cats-effect/2026-11-30-track-h-hotswap-notes.md); [C2-C5 notes](../../raw/project-decisions/2026-12-14-review-batch-19-conditions-c2-c5-notes.md); [Review batch 19 notes](../../raw/project-decisions/2026-12-14-review-batch-19-notes.md) (2026-12-14: all entries FAITHFUL, gate PASS on C1; conditions C1-C5 in `review/2026-12-14-review-batch-19.md`)

## Overview

Phase 7, batch 7.3, track H. Mirror of `std.NonEmptyHotswap` and the deprecated `std.Hotswap` (twins: `Hotswap` is a wrapper over `NonEmptyHotswap.empty`), with `F = IO`. Difftest ops `hsUse`, `hsSwap`, `hsGet`, `hsClear` (format v2). Six registered statements: one refuted (CE-0100: `get` after the close keeps its permit; a later `swap`/`clear` hangs), five `open`. Codec namespaces 100 (closures), 101 (descriptors, resource codes), 102 (Props harness). Error codes `10000001`-`10000004` (`ns * 100000 + k`; decision 68: namespaces ≥ 100 work, codes are `Nat`).

## Files

| File | Content |
|---|---|
| `Std/Hotswap.lean` | Mirror: closures `HL`, descriptors `HD`, `useIO` (4 factory kinds + `use`), `swapIO`, `getUseIO`, `getOptUseIO`, `clearIO`, `hswapIO`; variants 1-20 (battery), 50 (fixed twin) |
| `Props/Phase7/Hotswap.lean` | Harness `HH` (instrumented user resources, fiber scripts, late ops), six statements `hsXV v`, `seqLog` |
| `Proofs/Phase7/HotswapCommon.lean` | `WellFormed` of the run inputs, `runK`, the break lemmas (light) |
| `Proofs/Phase7/HotswapRuns/R_<run>.lean` | Kernel runs in chunks of 70 micro-steps (state literals), the observations of the last chunk (generated, `tools/HsRuns/gen.py`, `Dump.lean`); heavy |
| `Proofs/Phase7/HotswapBattery.lean` | CE-0100 refutation, fixed twin, witnesses, battery (heavy root) |
| `tools/HsSmoke/Main.lean` | `lake exe hssmoke [runs]` |
| `difftest/src/main/scala/cats/effect/std/HotswapShim.scala` | The deprecated `Hotswap` without deprecation warnings |

## Mirror notes

- Every `Resource` of the file is folded by hand, as `Resource#fold` and `allocatedCase` do it: `exclusive` = `makeFull(poll => poll(acquireN(Long.MaxValue)))(_ => releaseN(Long.MaxValue))`; `exclusive.mapK(poll).onCancel(Resource.eval(fin)).surround(body)` = `bracketFull(poll2 => poll2(uncancelable(poll3 => gpoll(poll(uncancelable(resource))).map(...)).flatMap(rel2)).onCancel(fin.flatMap(_ => unit)))(_ => body)(release)`, with `rel2 = ec => rel(ec).guarantee(unit >> unit)` (track G `guaranteeIO`).
- User resources: the track Res mirror (`ResourceUse.allocatedIO`); `next.map(_.some)` of `Hotswap#swap` is a `Bind` with `HL.someK` (`resOfH`, `bindH` extend `UEnv`).
- `Long.MaxValue` permits are `Nat` (no overflow in reachable states). `raise(...)` is an `Error` node, not a throw of the lambda (difftest finding, below). `_.get` of `Hotswap#swap` throws inside the lambda (`NoSuchElementException`).
- The Option kinds: `NonEmptyHotswap.empty` (`R = Option`), its `getOpt` and `clear` extensions; `Hotswap#get` = `getOpt`.

## Difftest

Ops (format v2): `hsUse` (`kind` 0-3, `res` for kinds 0 and 3, `x`, `k`), `hsSwap` (`h`, `res`), `hsGet` (`h`, `y`, `e`), `hsClear` (`h`); value `{"t":"hs"}` (never printed). [Format](../methodology/difftest-program-format.md). Generator `tpl_hs` (own RNG `p_hs`, name base 100000): resources with trace markers `9_7xx_xxx`, fibers, cancels, raises, self-cancel, escape and late ops; the CE-0100 shape (late `get` in an unjoined fiber, then a late `swap`) ends `blocked` on both sides. Library exceptions in `drive.py` `LIB_EXNS`, `Prog.userCodeV?`, `Replay.errText`.

- First run (1,500 cases, seed 100): 7 mismatches (`steps`/`schedule`, small auto-yield thresholds): `raise` was a throw of the lambda (one run-loop iteration less than the `Error` node). Model bug, fixed; the 7 cases agree.
- **Final-harness run** (`opcount.py --seeds S --n 28500 --boost tpl_hs=12.5`, one process per seed, then `--start 28500 --n 29100` for seeds 100 and 101; the rule below for the default mix does not change these cases): **86,700 cases, all agree** (seed 100: 29,100; 101: 29,100; 102: 28,500). One case (`g102-16436`) was binned `hang` (the Lean batch timeout expired under load 66; Lean alone needs 1,927 s and 2.1 GB for it); rerun with no timeout: agrees on all compared fields. Mismatches: 0.

| Op | seed 100 | seed 101 | seed 102 | total |
|---|---|---|---|---|
| `hsUse` | 25,758 | 25,547 | 25,151 | 76,456 |
| `hsSwap` | 23,044 | 22,814 | 22,407 | 68,265 |
| `hsGet` | 20,240 | 20,017 | 19,839 | 60,096 |
| `hsClear` | 16,956 | 16,925 | 16,640 | 50,521 |

- Default mix (`p_hs` × weight < 1, the self-test): `tpl_hs` joins every fiber and omits the late CE-0100 shape, because both end `blocked` in Scala v3.7.1 (CE-0100) and broke the self-test bound on blocked + fuel outcomes (25.0%, baseline 24.8%). Boosted runs (`p_hs` × weight ≥ 1) are unchanged: 3,012 sampled cases identical. Not a gate change.

## Properties (`Props/Phase7/Hotswap.lean`)

Harness: resource `j` = `applyFull(poll => poll(as[j]).map(_ => (i, rel)))` with a fresh instance `i` and `rel = ec => markRel(i) *> rels[j]`; leases `uncancelable(poll => enter(r) *> poll(bs[k].attempt).onCancel(leave(r)) *> leave(r))`; fiber scripts of `swap`, `get`, `getOpt`, `clear`, each `attempt`ed and logged; cancels; late ops after the close. The root joins every fiber before the `use` body ends (lesson of batch 7.2: the model stops when the root ends).

| Entry | Status | Claim |
|---|---|---|
| `std.Hotswap.releaseOnce` | open | every instance released at most once, every state |
| `std.Hotswap.noLeak` | open | root done ⇒ every acquired instance released exactly once |
| `std.Hotswap.leaseSafe` | open | no lease on a released instance; no release while a lease is open |
| `std.Hotswap.swapOrder` | open | pure acquires, no `clear`, no cancels: a release in the body happens while another instance is live |
| `std.Hotswap.seqSpec` | open | one script, pure user code: `Succeeded(())` and the log = `seqLog` (success companion, decision 63) |
| `std.Hotswap.noDeadlock` | refuted (CE-0100) | pure user code: every stopped run `Succeeded(())`, late ops give the documented errors |

Battery (decision 63, kernel, `HotswapBattery`): factory, `swap`, `get.use`, `clear`, `getOpt.use` × raises, hangs, drops, doubles: 20 rows; the drops of `get`/`getOpt` (no lock) break `leaseSafe`, all others break `seqSpec`.

## CE-0100

Scenario D (found through the difftest self-test, 2026-11-30): a `get` that took its permit before the close sets `Finalized` and reads the state after keeps the permit, so the release of the hotswap itself waits forever and later `get`s queue behind it. Default runtime: 20/20 runs hang (4 fibers calling `get.use_` during the close). Control `reproducers/CE-0100/ControlD.scala` (2026-12-14): original 39/40, a copy whose `get` gives the permit back before it raises 0/40. The golden difftest cases `hsD-*` (`track_h_hotswap.jsonl`) pin the shape: 16 of 19 end `blocked` on both sides. The registered harness cannot express D (it joins every fiber before the close). Priority medium.

`get` = `makeFull { poll => poll(semaphore.acquire) *> state.get.flatMap { ...; case _ => raise } }(_ => release)`: on `Finalized` the acquire raises after it took a permit, and `makeFull` registers no release. A later `swap` allocates `next`, then waits in `acquireN(Long.MaxValue)` forever; `next` stays open. Scaladoc: a `swap` after the lifetime "will raise an error, but will ensure that all resources are finalized"; `Hotswap#clear` after the lifetime "results in an error". Priority medium (record `bugs/CE-0100.yaml`): scenarios A-C alone are a use after the scope (low), but scenario D is a common shutdown shape (a `get` concurrent with the close hangs the release). Likely not intended. Lean: `hsNoDeadlock_refuted` (run `ref`, 156 micro-steps, blocked); fixed twin 50 (`semaphore.release *> raise`). Reproducer: v3.7.1, series/3.x, series/3.7.x.

## CE-0149

Track N9 (Phase 8 batch 8.14). `Hotswap#swap` (deprecated, public) promises to return "the newly allocated `R`" (`Hotswap.scala:57-58`). Since 3.7.0, `Hotswap.create` wraps `NonEmptyHotswap.empty`, and `swap` is `nes.swap(next.map(_.some)) *> get.use(_.get.pure[F])` (`Hotswap.scala:109-113`): two lock sections. Between them, a concurrent `swap` installs its own resource (then `swap` returns the other fiber's `R`), or a concurrent `clear` empties the hotswap (then `_.get` throws `NoSuchElementException` after a successful swap). v3.6.4 returned its own `r` under one lock section.

- Statement `std.Hotswap.swapReturnsOwn` (`Props/Phase8/HotswapSwapOwn.lean`, heavy registry entry): kinds 2 and 3, pure user programs, no cancels, no late ops, all schedules: a stopped run is `Succeeded(())`, and each `swap j` result is `Right(i)` with instance `i` of resource `j`.
- Refuted: `hsSwapOwn_refuted` (run `own_ref`: `[swap 1]`, `[swap 2]`, schedule `pick 0` × 109 then `preempt`: fiber 0 allocated instance 0, its swap returns instance 1); `hsSwapOwn_refuted_clear` (`own_clr`: `NoSuchElementException`). Witness `swapOwn_sat` (FIFO). Wrong function: variant 7 (`swapOwn_v7`).
- The runs: `Proofs/Phase8/HotswapSwapOwnRuns/R_*` (generated by `tools/HsRuns/gen_n9.py`, which reuses `gen.py` and `Dump.lean`; `Dump.lean` has the new inputs `own_*` and `preOf`). `runP_fifo_prefix` (`Proofs/Phase8/HotswapSwapOwnCommon.lean`) turns `k` choices `pick 0` into the FIFO run, so the run with one `preempt` is FIFO chunks, one `preempt` chunk, FIFO chunks.
- Real library: `reproducers/CE-0149` (default runtime, 200 rounds): v3.7.1 181/200 (wrong resource) and 93/200 (`NoSuchElementException`); series/3.x and series/3.7.x reproduce; v3.6.4 0/200. TestControl does not show it. Priority low; `maybe_intended` possible (the maintainers call the old API broken; the PR #4267 review accepted the leak of the `R` outside the lock, but did not discuss a wrong `R` or a raise). Record: `bugs/CE-0149.yaml`.
- The track H raw note named this shape in 2026-11 ("Other observation"), but did not check it on the real library; statement 4 allows the `NoSuchElementException` in fiber results.
- Review batch 34 ([review](../../review/2026-12-16-review-batch-34.md)): FAITHFUL (refuted). Notes: the fix sketch in the record makes the lock wait uncancelable (the inner `poll` of `nes.swap` is a no-op under an outer `uncancelable`); a cell variant `nes.swap(next.evalTap(r => cell.set(r.some)).map(_.some)) *> cell.get.map(_.get)` keeps the cancel point (N2, not verified). No fixed twin (v3.6.4 `swap`) in the model (N3). The conclusion names the resource index, not the allocating fiber (N4).
- Track N10 (review 34 N3): fixed twin variant 51 (`Std/HotswapFixedSwap.lean`, the one-lock `swap` of v3.6.4 `Hotswap.scala:131-139` adapted to the `Option` state; wrapper environment, variant 0 unchanged). On the refuting runs (`fix_ref`, `fix_clr`, 263 and 245 steps) each swap returns its own instance (`fix_ref_own`, `fix_clr_own` in `Proofs/Phase8/HotswapSwapOwnFixed.lean`, heavy); variant 0 breaks on the same runs (`own_ref_not`, `own_clr_not`). Schedule search over one preemption point (k = 0..129, both inputs): variant 0 breaks for k = 109..129, variant 51 never. Evidence, not a proof for all schedules ([track N10 notes](../../raw/project-decisions/2026-12-16-phase8-track-n10-notes.md)).
- Review batch 35 ([review](../../review/2026-12-16-review-batch-35.md)): variant 51 checked against `v3.6.4` `Hotswap.scala:131-139` (`FL.useAs` = `swapFinalizer(Acquired(Some(r), fin)).as(r)` inside the lock section; `get`, `getOpt`, `clear`, factory and finalizer as variant 0); `Std/Hotswap.lean` unchanged. Review 34 N3 closed; `std.Hotswap.swapReturnsOwn` stays FAITHFUL.

## See Also

- [Semaphore and Mutex model](semaphore-mutex-model.md)
- [Resource use, allocated, both](resource-use-both-model.md)
- [guarantee and bracket model](bracket-model.md)
- [Supervisor model](supervisor-model.md)
- [Differential testing](../methodology/differential-testing.md)
- [Agent workflow and review protocol](../methodology/agent-workflow.md)
- [Phase 8 search](../methodology/phase8-search.md) (track N9: CE-0149; track N10: fixed twin)
