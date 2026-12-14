# Track M notes: MapRef mirror, difftest, statements (2026-12-14)

Own findings of Phase 7 batch 7.4, track M (decision 71). Source: Cats Effect v3.7.1,
`std/shared/src/main/scala/cats/effect/std/MapRef.scala` (MR), `std/jvm-native/.../MapRefCompanionPlatform.scala` (MRP),
`kernel/shared/.../Ref.scala`, `kernel/jvm-native/.../SyncRef.scala`.

## Mirror

- Four implementations, mirrored as twins: kind 0 `ConcurrentHashMapImpl` (MR:161-270), kind 1
  `ScalaConcurrentMapImpl` (MR:327-436, TrieMap), kind 2 one immutable map + `Ref.lens` (MR:138-159),
  kind 3 sharded immutable maps (MR:72-131, shard `abs(k.## % n)`).
- Nine factories in the difftest (`f` 0..8): ofCHM, inCHM, apply, ofTrie, inTrie, ofSingle, inSingle,
  ofSharded n, inSharded n. `n = 0` raises `IllegalArgumentException("Shards count should be greater than zero")`;
  the difftest maps it on both sides (Lean code `mrIaeCode = 13000001`).
- 17 operations: get, set, getAndSet, update, modify, tryUpdate, tryModify, access (+ setter),
  getAndUpdate, updateAndGet, modifyState, tryModifyState, unsetKey, setKeyValue, getAndSetKeyValue,
  updateKeyValueIfSet, modifyKeyValueIfSet; each plain or through `withDefaultValue`.
- Immutable maps compare by reference in `SyncRef.compareAndSet`. The mirror gives every new `Map`
  object a fresh id. Scala 2.13/3 `Map1..Map4` keep their class for at most 4 keys; the generator uses keys 0..3.
- Variant 150 (read and write in two steps) first failed on the lens kinds: a `delay` thunk returned a
  program (illTyped). Fix: `srModIO`/`srUpdIO` read with `srGet`, then write in a later step with `srWrite c g mode`.

## Difftest

- Generator `tpl_mr` (weight 1.0, `p_mr 0.08`), user fns 10-14 (Option behaviours), 109 fixed cases
  (`difftest/cases/mapref.jsonl`), all agree.
- `opcount.py --n` is an END index (`range(start, n)`), not a count. A first tail run with `--n 12000`
  did nothing.

## Statements and results

- `seqSpec`: one specification for all 9 factories. `#eval` smoke: the mirror meets it for all
  factories on a 40-answer script. Kernel witnesses `seq_sat_0..8`.
- `access.keyIndependent`: refuted (`MapRefAccess.mrAccessKeyIndep_refuted`, decide +kernel, about 15 s).
  Smoke: breaks for f 5-8 with n = 1 and f 5, 6 with n = 2; holds for f 0-4 and f 7, 8 with n = 2.
  Bug CE-0130, reproduced on v3.7.1, series/3.x (de84c01f76), series/3.7.x (c5a5e8dbb7).
- History: PR #2901 (merged 2022-06-16): djspiewak, "it's probably more reliable to just invalidate the
  B writes unconditionally"; commit 5d95d65ffa "Relax LensRef constraints". PR #4116 (merged
  2024-08-20) "Relax access semantics in MapRef implementations". So the behaviour is likely intended.
- `noLostUpdate`: witnesses `nlu_sat_chm`, `nlu_sat_single` (5 fibers, LCG schedule, choices 59 60).
  Variant 150 loses an update (`nlu_split_chm`, `nlu_split_single`; `#eval`: 5-10 of 60 schedules).
- Battery: 86 theorems: 63 op variants `vcode i w` (17 ops x 4, minus five meaningless doubles: ops 0,
  1, 7, 12, 13), 18 factory variants (raise, hang; 9 factories), variant 151 on factories 0 and 5, and
  three one-sided variants (`oneSided + v`, factories 3, 5, 7 with n = 2). All 86 break `seqSpec` on a
  3-op script; `#eval` pre-check: seqGood at variant 0. Kernel: part A 70 s, 0.96 GB; part B 49 s, 1.09 GB.

## Gotchas

- No smoke exe (like `acsmoke`) was needed: the statements are decidable per script and schedule, so
  `#eval` of `seqBad`/`nluBad` over generated scripts and LCG schedules in a scratch file did the smoke.
- A `Decidable (FacOK ..)` instance is needed for `by decide` hypotheses.
