# Hotswap model and CE-0100

> Sources: Cats Effect v3.7.1 (`std/.../NonEmptyHotswap.scala:23-182`, `std/.../Hotswap.scala:22-120`, `kernel/.../Resource.scala:156-208`, `:388-416`, `:464-531`, `:550-552`, `:572-591`, `:826-944`, `std/.../Semaphore.scala:76`, `:103`, `kernel/jvm-native/.../SyncRef.scala:30-95`, `kernel/.../Ref.scala:123-124`); own Lean, difftest and scala-cli runs; `gh search` (read only), 2026-11-30
> Raw: [Track H notes](../../raw/cats-effect/2026-11-30-track-h-hotswap-notes.md)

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
- Final-harness run: see the log entry of 2026-11-30 (seeds 100-102).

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

`get` = `makeFull { poll => poll(semaphore.acquire) *> state.get.flatMap { ...; case _ => raise } }(_ => release)`: on `Finalized` the acquire raises after it took a permit, and `makeFull` registers no release. A later `swap` allocates `next`, then waits in `acquireN(Long.MaxValue)` forever; `next` stays open. Scaladoc: a `swap` after the lifetime "will raise an error, but will ensure that all resources are finalized"; `Hotswap#clear` after the lifetime "results in an error". Priority low (use after the scope), likely not intended. Lean: `hsNoDeadlock_refuted` (run `ref`, 156 micro-steps, blocked); fixed twin 50 (`semaphore.release *> raise`). Reproducer: v3.7.1, series/3.x, series/3.7.x.

## See Also

- [Semaphore and Mutex model](semaphore-mutex-model.md)
- [Resource use, allocated, both](resource-use-both-model.md)
- [guarantee and bracket model](bracket-model.md)
- [Supervisor model](supervisor-model.md)
- [Differential testing](../methodology/differential-testing.md)
- [Agent workflow and review protocol](../methodology/agent-workflow.md)
