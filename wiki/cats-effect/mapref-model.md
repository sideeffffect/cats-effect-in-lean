# MapRef model

> Sources: Cats Effect v3.7.1 (`std/.../MapRef.scala`, `std/jvm-native/.../MapRefCompanionPlatform.scala`, `kernel/.../Ref.scala`, `kernel/jvm-native/.../SyncRef.scala`); cats-effect PRs #2901 and #4116 (read-only `gh`); own Lean, difftest, kernel and smoke runs, 2026-12-14
> Raw: [Track M notes](../../raw/cats-effect/2026-12-14-track-m-mapref-notes.md); [Review batch 20 notes](../../raw/project-decisions/2026-12-14-review-batch-20-notes.md)

## Overview

Phase 7, batch 7.4, track M (decision 71). Mirror of `std.MapRef[IO, K, Option[V]]`: four implementations as twins, nine factories, 17 operations, plain and through `withDefaultValue`. Difftest ops `mr*` (format v2). Three registered statements: one refuted (bug CE-0130), two `open` with kernel witnesses. The decision 63 battery is complete (86 theorems). Codec namespaces 130 (closures), 131-133 (Props harness).

## Files

| File | Content |
|---|---|
| `CatsEffectInLean/Std/MapRef.lean` | Mirror (`opIO i m k d arg`, `factoryIO f n init v`); battery variants |
| `CatsEffectInLean/Props/Phase7/MapRef.lean` | Harness (`SQ`, behaviours `BH`, `NL`), `seqSpec`, the 3 statements |
| `CatsEffectInLean/Proofs/Phase7/MapRefDefs.lean` | `seqBad`, `nluBad`, `breaks_of_*` lemmas |
| `CatsEffectInLean/Proofs/Phase7/MapRefAccess.lean` | Refutation `mrAccessKeyIndep_refuted` (default build, about 15 s) |
| `Proofs/Phase7/MapRefBattery{A,B}.lean`, `MapRefWitness.lean` | Kernel runs (lean_lib `HeavyProofs`, decision 69) |
| `difftest/cases/gen_mapref.py`, `mapref.jsonl` | 109 fixed difftest cases |

## Mirror facts

- Kinds: 0 `ConcurrentHashMapImpl` (`MR:161-270`; also `MapRef.apply` for `IO`), 1 `ScalaConcurrentMapImpl` over `TrieMap` (`MR:327-436`, `MRP:24-32`), 2 one immutable map with `Ref.lens` (`MR:138-159`), 3 sharded immutable maps (`MR:72-131`, shard `abs(k.## % n)`).
- Kinds 2 and 3 run `LensRef` (`Ref.scala:409-461`) over `SyncRef`. `LensRef.access` delegates to `SyncRef.access` (`Ref.scala:454-458`): the setter is `compareAndSet` on the whole map, by reference (`SyncRef.scala:47-52`). Kinds 0 and 1 compare only the key's own value (`replace`, `putIfAbsent`, `remove(k, v)`).
- Reference equality of immutable maps: the mirror gives each new `Map` object a fresh id. This is exact for at most 4 keys (`Map1`..`Map4`); the generator uses keys 0..3.
- `ofShardedImmutableMap(0)` raises `IllegalArgumentException`. The difftest maps it on both sides (`mrIaeCode`).
- Wrappers: `withDefaultValue` (`LiftedRefDefaultStorage`, `MR:449-520`) with universal equality; `MapRefOptionOps` (`MR:522-549`).

## Statements

| Id | Claim | Status / witness / wrong function |
|---|---|---|
| `std.MapRef.seqSpec` | One fiber, any script of all 17 operations, any factory (shard count ≥ 1), any initial map: every run that stops ends `Succeeded(())` with exactly the specified answers. One specification for all factories (twins). Hypothesis: no `access` with a set of another key before its setter | open; `seq_sat_0..8` (33 ops, 40 answers, each factory); battery (86) |
| `std.MapRef.access.keyIndependent` | The same, also when another key is set between `access(k)` and the setter: the setter writes and returns `true` | **refuted** (`mrAccessKeyIndep_refuted`, `ofSingleImmutableMap`); CHM meets it, one shard breaks it, two shards meet it; bug CE-0130 |
| `std.MapRef.noLostUpdate` | Fibers each run one increment (8 kinds of update; the function adds 1 or raises), cancels, joins: `Succeeded(Some(fin))` with `a0 + okJoined ≤ fin ≤ a0 + okOps` | open; `nlu_sat_chm`, `nlu_sat_single`; variant 150 (read, then write in a later step) loses an update (`nlu_split_*`) |

## CE-0130 (2026-12-14)

- For the single-map factories, a write to key 1 between `access(0)` and its setter makes the setter return `false`. CHM and TrieMap return `true`. Same for two keys in one shard.
- Reproduced on v3.7.1, `series/3.x`, `series/3.7.x` (`reproducers/CE-0130/Repro.scala`).
- Likely intended: PR #2901 (merged 2022-06-16) chose to "invalidate the B writes unconditionally"; PR #4116 (2024-08-20) relaxed `access` in the map implementations. Priority low: a doc and twin mismatch.

- Review batch 20: deliberate behaviour. Commit `5d95d65ffa` ("Relax LensRef constraints", 2022-04-18) removed the per-key check `lensGet(a) eq snapshotB` from `LensRef.access`. Record CE-0130 as a documentation gap, not a library bug (condition C4). `MR:27` is the "total map" line. Done by track F: `kind: doc`, citations `:28` → `:27`, refutation kept; the two `MapRefInvariant` inventory rows are `todo` (C5) ([C2-C6 notes](../../raw/project-decisions/2026-12-14-review-batch-20-conditions-c2-c6-notes.md)).
- The 4-key limit of the identity model does not narrow a statement: identity matters only for the `access` setter after a write in its window, and the `seqSpec` domain writes a different value there (review batch 20, flag 5).

## Results (2026-12-14)

- Smoke by `#eval` (scratch file): the mirror meets `seqSpec` on the 40-answer script for all 9 factories; the cross-key `access` case breaks for factories 5-8 with one shard and 5, 6 with two shards. Variant 150 loses updates in 5-10 of 60 schedules.
- Kernel (`HeavyProofs`): battery A 70 s (0.96 GB), B 49 s (1.09 GB); `MapRefWitness` 1041 s (12.1 GB, machine shared with track D). The 33-operation `seq_sat` script over 9 factories is the costly part.

## Difftest counts (2026-12-14)

Seeds 131-133, 48,000 cases each, `opcount.py --boost tpl_mr=12.5` (binary built before the variant 150 change; variant 0 paths are the same, and the 109 fixed cases agree with the new binary too): 144,000 of 144,000 cases agree, 0 mismatches, 0 unsupported. Agreeing cases per op: `mrNew`, `mrGet` 127,086; `mrSet` 54,368; `mrGetAndSet` 54,521; `mrUpdate` 54,381; `mrModify` 54,346; `mrTryUpdate` 58,127; `mrTryModify` 58,079; `mrAccess`, `mrSetter` 63,671; `mrGetAndUpdate` 54,380; `mrUpdateAndGet` 54,540; `mrModifyState` 61,632; `mrTryModifyState` 61,346; `mrUnsetKey` 54,534; `mrSetKeyValue` 54,685; `mrGetAndSetKeyValue` 58,325; `mrUpdateKeyValueIfSet` 61,804; `mrModifyKeyValueIfSet` 61,709 (each op above 17,900 per seed). Time: about 3,300 s per 20,000 cases at load 13. Fixed cases: 109 of 109 agree.

## Gotchas

- `opcount.py --n` is an end index, not a count: a tail run needs `--start 36000 --n 48000`.
- A `delay` thunk that returns a program is illTyped in the mirror: split read and write into two steps (`srModIO`, `srUpdIO`, `srWrite`).

- `difftest/py/selftest.py` has a 60 s limit. With the MapRef parts (`p_mr 0.08`) it took 53.7 s, 54.3 s, 60.4 s, 62.9 s and 70.2 s here at load 9-14 (machine shared with track D). The time depends on load; CI shows the real margin.

- The first `MapRefWitness` had a recursive `choices` (LCG schedule). `check_heavy_module.sh` rejected its `choices._unsafe_rec` (partial), as [proof hygiene](../lean/proof-hygiene-and-agent-tooling.md) says. Now a `List.foldl`; an `#eval` showed the same lists for 100 seeds and lengths 0-69.

## See Also

- [AtomicCell model](atomiccell-model.md) (same harness pattern, decision 63 battery)
- [Difftest program format](../methodology/difftest-program-format.md) (ops `mr*`, user fns 10-14)
- [Bug history](bug-history.md)
- [Semantics](semantics.md)
