# Phase 8 track N6 notes (batch 8.11, 2026-12-15)

Own findings of the track N6 agent. Task: decision 93 ([batch 8.11 start](2026-12-15-phase8-batch11-start.md)). Task 1: CE-0145 follow-ups (every path where `Resource` or std code calls user code between the acquire and the attach of the release). Task 2: new candidates in `IO.race`/`both` cancel paths, `Ref.modify`/`MapRef`, `Dispatcher`/`Supervisor`.

## Result

- One new bug: **CE-0146** (`bugs/CE-0146.yaml`). `Resource#guaranteeCase` (`Resource.scala:593-608`) evaluates `fin(Outcome.Succeeded(...)).use_` as the receiver of `.handleErrorWith` (`:599`). A `fin` that throws for `Succeeded` leaves the `flatTap` function of `IO#guaranteeCase` (`IO.scala:529`) before the release handler exists. The resource leaks, also under `use` (unlike CE-0145). PR #4630 does not fix it.
- Registry `kernel.Resource.guaranteeCase.releaseOnFinError`, refuted. Inventory rows `kernel.Resource.guaranteeCase`, `kernel.ResourceMonadCancel.guaranteeCase`, `kernel.Resource.applyFull`, `kernel.Resource.use_` → `modelled`.
- Ids used: CE-0146 only. Codec namespace used: 161 (`Model/ResourceGuarantee.lean`, `GLam`/`GSrc`). 162–164 unused. Collision check: `grep -rnE "def *ns *: *Nat *:= *1[56][0-9]|cloVal 1[56][0-9]" CatsEffectInLean tools` shows 151, 154, 160 and the new 161 only.

## Task 1: CE-0145 follow-up audit

Probe `spikes/n6-probe/Probe.scala` (scala-cli, a `make` whose release sets a flag, then a throwing user function at the site). Versions: v3.7.1; series/3.x = publishLocal `3.7.1-89-de84c01` (head `afba151302` differs only in `liftK`, `Async.scala`, `GenSpawnInstances.scala`); series/3.7.x = publishLocal `3.7.1-15-2f94201` (with PR #4630; head `518f1bd085` differs only in `IO#timeoutTo` and `GenTemporal`).

| Site | Scenario | v3.7.1 | series/3.x | series/3.7.x | Decision |
|---|---|---|---|---|---|
| `Resource#guaranteeCase` `:599` | G1 `fin` throws for `Succeeded`, `use_` | leak | leak | leak | **separate defect, CE-0146** |
| same | G2 same, `allocated` | leak | leak | leak | CE-0146 |
| `ResourceMonadCancel#guaranteeCase` `:1447-1449` | G3 `MonadCancel[RIO, Throwable].guaranteeCase` | leak | leak | leak | CE-0146 (delegates) |
| twin | G4 `fin` returns `Resource.raiseError` | releases | releases | releases | handler works |
| kernel default `MonadCancel#guaranteeCase` | G5 `fin` throws | leak | leak | releases | same root cause as CE-0145 (`allocatedCase`, fixed by PR #4630) |
| `Resource#guarantee` | G6 constant `fin` | releases | releases | releases | no user call before the handler |
| `Resource.both`, `par`, `parTupled` | B1–B3 | releases | releases | releases | fold-based; safe |
| `SemigroupK#combineK` | B4 | `Right`, not released | same | same | IO `combineK` falls back; `allocated` returns the finalizer: not a leak |
| `Resource#mapK` | M1 `use_` | releases | releases | releases | safe |
| `Resource#mapK` | M2 `allocated` | leak | leak | releases | same root cause as CE-0145 (the `Bind` case defers `f0` into `flatMap`) |
| `evalOn`, `start`, `handleErrorWith`/`attempt`, `race`, `memoize` | E1, S1, H1, R1, U1 | leak | leak | releases | same root cause as CE-0145 |

Also same root cause (read, through `allocatedCase`): `onCancel`, `Resource.uncancelable`, `cont`, `flattenK`, `forceR`, `Hotswap`/`NonEmptyHotswap#swap`, `getOpt`, `memoizedAcquire`. No new record for these (CE-0145 covers them).

Not filed:

- `Resource#mapK`, `Eval` and `Allocate` cases: the `FunctionK` is applied when the term is built. A throwing `FunctionK` is an exotic input (X2 of the N5 audit).
- `allocatedCase` `:508`: `.onCancel(rel(ExitCase.Canceled))` builds the release for `Canceled` at once (deterministic; X3). Note: review batch 30 cites `:509` for this; `:509` is `.onError`, the eager call is at `:508`.
- `IO#guaranteeCase` builds `fin(Outcome.canceled)` at once (`IO.scala:525`, A4 of track N5). The difftest shows it again: `rGuaranteeCase` with a throwing `other` branch fails before the acquire, with no event and no leak (`resgc-othrow-*`).

## Lean

- `Model/ResourceGuarantee.lean` (namespace 161): mirror of `Resource#guaranteeCase` (`:593-608`) over the Phase 5 `allocatedCase` and the Bracket `guaranteeCaseIO`. Closures `GLam.alloc` (the `applyFull` function), `pf` (the `guaranteeCase` partial function), `errH`, `relErrK`; fixed twin `allocFixed`, `pfFixed`, `deferUse` (`(F.unit >> fin(...).use_)`); source `GSrc.pollAc`. `useAllocRoot` = `bracketFull(allocate)(foldUse)(foldRel)` (`use_`).
- Statement `ReleaseOnFinErrorWith envOf rootOf` (`Props/Phase8/ResourceGuaranteeCase.lean`): pure acquire, release emits `t`, `fin(Canceled)` = `Resource.unit`; if `fin(Succeeded)` returns `pure ()`, summary `succeeded ()` and output `[t]`; if it throws a non-fatal `e`, summary `errored e` and output `[t]`. Promise: `use` Scaladoc (`Resource.scala:198-199`) and the handler twin at `:599-601`.
- Proofs (`Proofs/Phase8/ResourceGuaranteeCase.lean`): `guaranteeCaseReleasesOnFinError_refuted` (fuel 200, `decide +kernel`: `errored 5`, output `[]`); `mirror_ret_run`, `mirror_raise_run` (the other cases release); fixed twin `fixed_throw_run`, `fixed_ret_run` (output `[101]`); wrong functions `wrong_err`, `wrong_cancel`, `wrong_skip`. Axioms: `propext`, `Quot.sound`. Module build 11 s, about 1 GB.
- Model check with `#eval` before the statement: leak; ret `[101]`; raise `[101]`; fixed `[101]`. Same as the real library.

## Reproducer

`reproducers/CE-0146/Repro.scala`: (A) `use_`, (B) `allocated`, (C) `MonadCancel[RIO, Throwable].guaranteeCase` leak; (T1) `fin` raises and (T2) a fixed copy release. `scripts/run_reproducers.sh CE-0146`: `REPRODUCED CE-0146` on 3.7.1, 3.7.1-89-de84c01 and 3.7.1-15-2f94201.

## Difftest

- New resource node `rGuaranteeCase(res, succ, other)`: `I_R(res).guaranteeCase { case Succeeded(_) => I_R(succ).map(_ => ()); case _ => I_R(other).map(_ => ()) }`. `rThrow` is allowed at the top of `succ` and `other` (then `fin` throws). Scala `Ast`/`Interp`/`Json`; Lean `Prog`, `Closure` (`rgRes`, `rgFin`, `rgVoid`), `Translate` (`trRes`, `rawEnv` = `rawEnvBase` + `ResourceGuarantee.gU`), `Env` (`LibClo.gcase`, GSrc sources); `typecheck.py`; decoder `#guard`s in `tools/Difftest/Tests.lean`.
- Generator `tpl_res_gc` with weight `tpl_resGc` = 0 by default. The default generator output is byte-identical to the base commit (SHA-1 of 500 cases of seed 1), so `selftest.py` does not change. `opcount.py --set tpl_resGc=3.4` turns it on (`p_res_gc` 0.3, so almost every case).
- Fixed cases `difftest/cases/resgc.jsonl` (`gen_resgc.py`, 146 cases: 73 replay + 73 TestControl). `drive.py check`: 73 agree, 73 TestControl `unsupported` on the Lean side (as `resthrow.jsonl`). Added to the two CI fixed-file lists. Real library: `sthrow` shapes end `errored 5` with trace `[1]` (no `101`) under every interpreter; `othrow` shapes fail before the acquire (trace `[]`); `sraise` releases (`[1, 60, 101]`).
- Mutation check: `Translate` with `gcResFixed` instead of `gcRes`: 22 mismatches (trace) of the 73 replay cases. Restored.
- opcount run 1 (seeds 181-183, 52,500 cases, `--set tpl_resGc=3.4`): 52,287 agree, **213 mismatches** (outcome), all with `rGuaranteeCase` (rAllocated 125, allocatedCase 120). Cause (model bug): `GLam.alloc` returned the release value of `poll(this.allocatedCase)` as is; that value is often `rel2` (`RelFn.guarantee`, `Resource.scala:490`). An outer Phase 5 `allocatedCase` applies an `Allocate`'s release with `Resource.applyRel`, which does not mirror `rel2` (fatal code `notMirroredCode` 900002). Example `g181-102`: `allocatedCase(rGuaranteeCase(make(..)).flatMap(_ => eval(raise 0)))`: Scala `errored 0`, model fatal 900002. First fix (rejected): `GLam.etaPair` mapped the result `(b, rel)` to `(b, relEta rel)` (an eta-expanded closure). Run 2 (same cases): 51,589 agree, **911 mismatches** (`steps`): the extra `.map` node is one more run-loop step, visible with `autoYieldThreshold` (example `g181-861`: Scala 20 steps, model 21). Second fix: no new `IO` node; `ResourceGuarantee.cloCallX` = the Phase 5 closures `allocK`/`onErrorH` (`Resource.scala:487-510`, same lines, same program shape) with `ResourceUse.applyRelX` for `rel(ec)`, other `Clo` as `Resource.cloCall`. Used by `gDisp` (proofs) and `Env.dispatch` (difftest). It differs from Phase 5 only where `applyRel` gives `notMirroredCode`. After it: the 40 printed mismatch cases of runs 1 and 2 agree, and the fixed files `resgc`, `resthrow`, `resuse`, `resource` agree; the CE-0146 proofs build unchanged.
- opcount run 3 (second fix): `opcount.py --set tpl_resGc=3.4`, seeds 181-184, 57,500 cases, all agree: rGuaranteeCase 50,734 agreeing cases (per seed 15,534 / 15,357 / 15,441 / 4,402), rThrow 26,717, rUse 27,249, allocatedCase 20,230, rAllocated 17,240. Seeds 181-183 are the cases of runs 1 and 2; seed 184 (5,000 cases) was added to reach 50,000 cases with the op. ([Resource use model](../../wiki/cats-effect/resource-use-both-model.md#difftest-format-v2)).

## Task 2: new candidates

Probe `spikes/n6-probe/Probe2.scala` (v3.7.1, TestControl).

| # | Candidate (source) | Result | Decision |
|---|---|---|---|
| R3 | `GenSpawn#race` rule 3: "If the winner completes with `Canceled`, the race returns the result of the loser" (`GenSpawn.scala:378-390`); `IO.race` uses the default (`IO.scala:1788-1789`) | `race(canceled, sleep(1s).as(7))` is `Canceled`: the code runs `f.cancel *> f.join` (`:409`, `:420`), so the loser is canceled first. `race(cede;cede;canceled, pure 7)` gives `Right(7)`; an uncancelable loser gives `Right(7)` | deliberate: commit `f368f52b92` (2023-02-21, "Corrected handling of self-cancelation within `timeout`") changed `poll(f.join).onCancel(f.cancel)` to `f.cancel *> f.join` and changed `GenSpawnLaws` with it; the Scaladoc was not changed. Open upstream issue #3456 ("inclusive race") discusses the semantics. Same family as R1 of track N4. Not stated |
| B3 | `GenSpawn#both` rule 3: winner `Canceled` → loser and race canceled | `both(canceled, never.onCancel(set))`: `Canceled`, the loser's finalizer ran | matches; IO `both` uses the default (`IO.scala:1732-1733`), so there is no IO twin |
| F1 | `Ref#flatModify`: modification and effect in one uncancelable region (`Ref.scala:106-124`) | an outside cancel during the effect does not stop it (value 11) | matches |
| M1 | `MapRef.defaultedMapRef`: `access` law of `Ref` (`r.access.flatMap { case (v, s) => s(f(v)) } == r.tryUpdate(f).map(_.isDefined)`) and "default is stored as absent" | `access` and `tryUpdate` both `true`; set to default removes the key (`get` = default) | matches |
| — | `LensRef`, `catsInvariantForRef.imap`, `Ref#flatModifyFull`, `flatModifyState*` (read) | snapshot setter, masks as documented | no defect found |
| — | `Dispatcher`/`Supervisor` | the open entries and CE-0090/CE-0091 cover the cancel and close paths (dispsmoke, supsmoke); the N5 audit (A2) found the user calls guarded | no new candidate this round |

Duplicate searches for R3 (read-only): `gh search issues --repo typelevel/cats-effect "race winner canceled loser"`, `"race self-cancel"`: 0 results; `"race canceled"`: #3456 (open), #3998, #1132, #192 (closed, not this).

## Process notes

- The probe `Probe2.scala` ran (scala-cli, about 1 GB) while the opcount run was active: two heavy processes for about one minute. Available memory stayed above 38 GB.
