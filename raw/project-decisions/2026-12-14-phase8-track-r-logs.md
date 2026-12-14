# Phase 8 batch 8.3, track R: tool logs (2026-12-14)

Source: verbatim output of the repaired smoke tools (binaries built from the track R branch), run by track R. `EXIT`/`TIME` lines were added by the run script. `hssmokeOLD` is the `hssmoke` of commit 63f257e (old schedule draw) with the `var` mode added, built as a temporary local exe for this comparison only (not committed). Notes: [track R notes](2026-12-14-phase8-track-r-notes.md). Do not edit.

Additional results not in the notes: wider runs `bracketsmoke 1000000 12000000 nopoll`, `mrsmoke 60000 12000000`, `latchsmoke 30000 12000000 v0`: 0 violations. `hssmoke` variants 11 and 19 (no lock in `get`/`getOpt`) do not break `leaseSafe` in 200 runs (new schedules 0 and 0, old schedules 0 and 1); the 20-run battery reports them MISSED (exit 1). The kernel battery (`HotswapBattery`) breaks both.

## `bracketsmoke 1000000 12000000 nopoll`

```
sched check (review batch 22, C3): 1278 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); 145 seeds with no preemption in them
bracketsmoke runs 1000000 base 12000000 mode nopoll UserNoPoll(table) true
inputs drawn: 847 distinct (space 847: g = 0: 6 acquires x 11 x 11, g = 1: 11 x 11)
g = 0 (bracket), per acquire 0..5 (pure, cede>>, error, canceled, sleep>>, uncancelable): runs #[83303, 83330, 83336, 83325, 83335, 83330], distinct inputs #[121, 121, 121, 121, 121, 121]
g = 1 (guarantee): runs 500041, distinct inputs 121
(hypFail, done, violations, out of fuel, wrong-function breaks (every 10th run)): (0, 1000000, 0, 0, 15979)
OK: no violation
EXIT 0 TIME 751s
```

## `bracketsmoke 100000 11500000 bodypoll`

```
sched check (review batch 22, C3): 1278 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); 145 seeds with no preemption in them
bracketsmoke runs 100000 base 11500000 mode bodypoll UserNoPoll(table) false
bodypoll: finalizer pool applies no poll true; body pool applies a poll (14 -> 15) true
inputs drawn: 924 distinct (space 924: g = 0: 6 acquires x 12 x 11, g = 1: 12 x 11)
g = 0 (bracket), per acquire 0..5 (pure, cede>>, error, canceled, sleep>>, uncancelable): runs #[8339, 8319, 8328, 8331, 8325, 8339], distinct inputs #[132, 132, 132, 132, 132, 132]
g = 1 (guarantee): runs 50019, distinct inputs 132
bodypoll: distinct inputs with a poll in the body (use/fa = entry 14): 77 (space 77)
(hypFail, done, violations, out of fuel, wrong-function breaks (every 10th run)): (0, 100000, 0, 0, 1552)
OK: no violation
EXIT 0 TIME 74s
```

## `bracketsmoke 200000 11000000 nopoll`

```
sched check (review batch 22, C3): 1278 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); 145 seeds with no preemption in them
bracketsmoke runs 200000 base 11000000 mode nopoll UserNoPoll(table) true
inputs drawn: 847 distinct (space 847: g = 0: 6 acquires x 11 x 11, g = 1: 11 x 11)
g = 0 (bracket), per acquire 0..5 (pure, cede>>, error, canceled, sleep>>, uncancelable): runs #[16664, 16682, 16677, 16648, 16662, 16675], distinct inputs #[121, 121, 121, 121, 121, 121]
g = 1 (guarantee): runs 99992, distinct inputs 121
(hypFail, done, violations, out of fuel, wrong-function breaks (every 10th run)): (0, 200000, 0, 0, 3221)
OK: no violation
EXIT 0 TIME 147s
```

## `hssmoke 200 0 var 11 19`

```
sched check (review batch 22, C3): 1365 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); 170 seeds with no preemption in them
variant 11 (runs 200, base 0): violations 1..6 = #[0, 0, 0, 11, 0, 0]
variant 19 (runs 200, base 0): violations 1..6 = #[0, 0, 0, 0, 0, 0]
EXIT 0 TIME 1823s
```

## `hssmoke 20 11000000`

```
sched check (review batch 22, C3): 1365 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); 170 seeds with no preemption in them
v3.7.1: violations 1..6 = #[0, 0, 0, 2, 0, 0] (statement 4 = CE-0100), hypothesis failures 0 (of 20 per family)
fixed twin 50: violations 1..6 = #[0, 0, 0, 0, 0, 0]
variant 1: violations 1..6 = #[0, 0, 0, 20, 0, 20] (must break [6]): ok
variant 2: violations 1..6 = #[0, 0, 0, 20, 0, 20] (must break [6]): ok
variant 3: violations 1..6 = #[0, 7, 0, 2, 0, 12] (must break [6]): ok
variant 4: violations 1..6 = #[4, 5, 0, 2, 0, 12] (must break [6]): ok
variant 5: violations 1..6 = #[0, 0, 0, 14, 0, 12] (must break [6]): ok
variant 6: violations 1..6 = #[0, 0, 0, 14, 0, 12] (must break [6]): ok
variant 7: violations 1..6 = #[0, 0, 0, 10, 0, 12] (must break [6]): ok
variant 8: violations 1..6 = #[0, 0, 0, 2, 0, 4] (must break [6]): ok
variant 9: violations 1..6 = #[0, 0, 0, 7, 0, 5] (must break [6]): ok
variant 10: violations 1..6 = #[0, 0, 0, 7, 0, 5] (must break [6]): ok
variant 11: violations 1..6 = #[0, 0, 0, 2, 0, 0] (must break [3]): MISSED
variant 12: violations 1..6 = #[0, 0, 0, 4, 0, 5] (must break [6]): ok
variant 13: violations 1..6 = #[0, 0, 0, 3, 0, 8] (must break [6]): ok
variant 14: violations 1..6 = #[0, 0, 0, 3, 0, 8] (must break [6]): ok
variant 15: violations 1..6 = #[0, 0, 0, 2, 0, 3] (must break [6]): ok
variant 16: violations 1..6 = #[0, 0, 0, 2, 0, 3] (must break [6]): ok
variant 17: violations 1..6 = #[0, 0, 0, 5, 0, 12] (must break [6]): ok
variant 18: violations 1..6 = #[0, 0, 0, 5, 0, 12] (must break [6]): ok
variant 19: violations 1..6 = #[0, 0, 0, 0, 0, 0] (must break [3]): MISSED
variant 20: violations 1..6 = #[0, 0, 0, 3, 0, 12] (must break [6]): ok
EXIT 1 TIME 1813s
```

## `hssmoke 400 11000000 v0`

```
sched check (review batch 22, C3): 1365 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); 170 seeds with no preemption in them
v3.7.1: violations 1..6 = #[0, 0, 0, 34, 0, 0] (statement 4 = CE-0100), hypothesis failures 0 (of 400 per family)
EXIT 0 TIME 1815s
```

## `hssmokeOLD 200 0 var 11 19`

```
OLD variant 11 (runs 200, base 0): violations 1..6 = #[0, 0, 0, 11, 0, 0]
OLD variant 19 (runs 200, base 0): violations 1..6 = #[0, 0, 1, 0, 0, 0]
EXIT 0 TIME 1609s
```

## `latchsmoke 15000 11000000`

```
sched check (review batch 22, C3): 1365 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); 170 seeds with no preemption in them
latchsmoke runs 15000 base 11000000
CDL stats v0 (hypFail, viol1 awaitNotEarly, viol2 noLostWakeup, viol3 releaseTotal, blocked, passed): (0, 0, 0, 0, 5732, 3064)
CDL awaitCompletes v0 (viol, done): (0, 9268)
CDL noDeadlock v0 blocked: 0
CB stats12 v0 (hypFail, viol noEarlyTrip, viol exactGenerations, blocked, trips): (0, 0, 0, 5685, 10169)
CB stats34 v0 (hypFail, viol cancelNoHang, viol cancelRemoved, app, canceled): (0, 0, 0, 7503, 1114)
CB shapes v0 (raceViol, removalViol, removalCanceled): (0, 0, 825)
CB awaitCompletes v0 (viol, done): (0, 9437)
CB noDeadlock v0 blocked: 0
wrong functions: CDL v1 2205 v2 1943 v3 2271 v8 7983 v5 15000; CB v1 6808 v4 5691 v2 51 race v3 505 v5 12903 v6 10001
OK: no violation and no hypothesis failure (v0)
EXIT 0 TIME 958s
```

## `latchsmoke 30000 12000000 v0`

```
sched check (review batch 22, C3): 1365 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); 170 seeds with no preemption in them
latchsmoke runs 30000 base 12000000
CDL stats v0 (hypFail, viol1 awaitNotEarly, viol2 noLostWakeup, viol3 releaseTotal, blocked, passed): (0, 0, 0, 0, 11477, 6214)
CDL awaitCompletes v0 (viol, done): (0, 18523)
CDL noDeadlock v0 blocked: 0
CB stats12 v0 (hypFail, viol noEarlyTrip, viol exactGenerations, blocked, trips): (0, 0, 0, 11352, 20361)
CB stats34 v0 (hypFail, viol cancelNoHang, viol cancelRemoved, app, canceled): (0, 0, 0, 14995, 2220)
CB shapes v0 (raceViol, removalViol, removalCanceled): (0, 0, 1657)
CB awaitCompletes v0 (viol, done): (0, 18819)
CB noDeadlock v0 blocked: 0
OK: no violation and no hypothesis failure (v0)
EXIT 0 TIME 898s
```

## `memosmoke 20000 11500000 400`

```
sched check (review batch 22, C3): 1355 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); 154 seeds with no preemption in them
memosmoke schedules 20000 base 11500000 len 400
pure: done 20000 stuck(v0) 0 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
error: done 20000 stuck(v0) 0 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
canceled: done 17600 stuck(v0) 2400 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
cede-pure: done 20000 stuck(v0) 0 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
sleep-pure: done 20000 stuck(v0) 0 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
cede-canceled: done 18601 stuck(v0) 1399 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
unc-canceled: done 17992 stuck(v0) 2008 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
newRef: done 20000 stuck(v0) 0 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
never: done 0 stuck(v0) 0 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
wrong function pure: getsAgree viol 0 maxCounter 2
wrong function error: getsAgree viol 0 maxCounter 1
wrong function canceled: getsAgree viol 0 maxCounter 1
wrong function cede-pure: getsAgree viol 0 maxCounter 2
wrong function sleep-pure: getsAgree viol 0 maxCounter 2
wrong function cede-canceled: getsAgree viol 0 maxCounter 1
wrong function unc-canceled: getsAgree viol 0 maxCounter 1
wrong function newRef: getsAgree viol 20000 maxCounter 2
wrong function never: getsAgree viol 0 maxCounter 1
wrong function (get := fa): getsAgree viol 20000, maxCounter 2
OK: no new violation
EXIT 0 TIME 386s
```

## `memosmoke 40000 11000000 150`

```
sched check (review batch 22, C3): 1355 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); 154 seeds with no preemption in them
memosmoke schedules 40000 base 11000000 len 150
pure: done 40000 stuck(v0) 0 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
error: done 40000 stuck(v0) 0 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
canceled: done 35212 stuck(v0) 4788 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
cede-pure: done 40000 stuck(v0) 0 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
sleep-pure: done 40000 stuck(v0) 0 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
cede-canceled: done 37204 stuck(v0) 2796 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
unc-canceled: done 36030 stuck(v0) 3970 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
newRef: done 40000 stuck(v0) 0 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
never: done 0 stuck(v0) 0 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
wrong function pure: getsAgree viol 0 maxCounter 2
wrong function error: getsAgree viol 0 maxCounter 1
wrong function canceled: getsAgree viol 0 maxCounter 1
wrong function cede-pure: getsAgree viol 0 maxCounter 2
wrong function sleep-pure: getsAgree viol 0 maxCounter 2
wrong function cede-canceled: getsAgree viol 0 maxCounter 1
wrong function unc-canceled: getsAgree viol 0 maxCounter 1
wrong function newRef: getsAgree viol 40000 maxCounter 2
wrong function never: getsAgree viol 0 maxCounter 1
wrong function (get := fa): getsAgree viol 40000, maxCounter 2
OK: no new violation
EXIT 0 TIME 761s
```

## `mrsmoke 30000 11000000`

```
sched check (review batch 22, C3): 1343 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); 173 seeds with no preemption in them
mrsmoke runs 30000 base 11000000 fuel 3000
seqSpec (out of domain, holds, violations, not stopped, wrong runs (every 5th), wrong breaks): (4098, 25902, 0, 0, 5169, 4204)
noLostUpdate (hypFail, holds, violations, not stopped, wrong breaks variant 150): (0, 30000, 0, 0, 625)
OK: no violation
EXIT 0 TIME 984s
```

## `mrsmoke 60000 12000000`

```
sched check (review batch 22, C3): 1343 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); 173 seeds with no preemption in them
mrsmoke runs 60000 base 12000000 fuel 3000
seqSpec (out of domain, holds, violations, not stopped, wrong runs (every 5th), wrong breaks): (7985, 52015, 0, 0, 10383, 8400)
noLostUpdate (hypFail, holds, violations, not stopped, wrong breaks variant 150): (0, 60000, 0, 0, 1352)
OK: no violation
EXIT 0 TIME 1833s
```

## `ressmoke 20000 11000000 1000 3`

```
sched check (review batch 22, C3): 1382 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); 184 seeds with no preemption in them
ressmoke runs 20000 base 11000000 samples3 1000 depth3 3; table progOK true
parts 1/2: distinct (qa, f, viaParent) inputs: 242 of 242
parts 1/2 (done use, viol use, done flatMap, viol flatMap, not finished, wrong use breaks, wrong flatMap breaks (every 10th)): (20000, 0, 20000, 0, 0, 1211, 1044)
part 3 (premise false, holds, violation, inconclusive, hypFail): [818, 163, 0, 19, 0]
part 3 wrong function overMasked (premise false, holds, violation, inconclusive, hypFail): [818, 0, 163, 19, 0] (violation > 0 expected)
OK: no violation
EXIT 0 TIME 2652s
```

## `supsmoke 200 11000000`

```
sched check (review batch 22, C3): 1365 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); 170 seeds with no preemption in them
v3.7.1: violations 1..6 = #[0, 1, 0, 0, 0, 0], 7 = 0, hypothesis failures 0, done 170, blocked 21 (of 200)
variant 1: violations 1..6 = #[0, 37, 0, 200, 0, 0], 7 = 0 (must break [4]): ok
variant 2: violations 1..6 = #[0, 0, 0, 0, 200, 0], 7 = 0 (must break [5]): ok
variant 3: violations 1..6 = #[0, 37, 0, 200, 0, 0], 7 = 0 (must break [4]): ok
variant 4: violations 1..6 = #[0, 12, 176, 0, 0, 0], 7 = 0 (must break [3]): ok
variant 5: violations 1..6 = #[0, 0, 0, 200, 0, 0], 7 = 0 (must break [4]): ok
variant 6: violations 1..6 = #[0, 0, 0, 0, 200, 0], 7 = 0 (must break [5]): ok
variant 7: violations 1..6 = #[76, 13, 0, 122, 0, 0], 7 = 0 (must break [1]): ok
variant 8: violations 1..6 = #[0, 0, 0, 0, 0, 0], 7 = 181 (must break [7]): ok
variant 9: violations 1..6 = #[16, 31, 0, 0, 0, 0], 7 = 0 (must break [2]): ok
variant 10: violations 1..6 = #[0, 0, 0, 0, 0, 17], 7 = 0 (must break [6]): ok
variant 11: violations 1..6 = #[13, 0, 0, 0, 0, 0], 7 = 0 (must break [1]): ok
variant 12: violations 1..6 = #[0, 0, 0, 67, 0, 0], 7 = 0 (must break [4]): ok
EXIT 1 TIME 663s
```

## `supsmoke 6000 11000000 find`

```
sched check (review batch 22, C3): 1365 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); 170 seeds with no preemption in them
seed 11000055: s1 false, 2a at state (some 433), 2b false; halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.succeeded (CatsEffectInLean.Model.Val.unit))); aw false r true cv 1 rev true ps [0, 0, 1] ws [CatsEffectInLean.Model.IO.cede,
 CatsEffectInLean.Model.IO.ioCont (CatsEffectInLean.Model.Fn.user 69123256457),
 CatsEffectInLean.Model.IO.uncancelable (CatsEffectInLean.Model.Fn.user 4)] b CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit); status/runs/fins/rejected [(2, (2, (0, 0))), (3, (1, (1, 0))), (2, (1, (0, 1)))]
seed 11000970: s1 false, 2a at state (some 412), 2b false; halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.succeeded (CatsEffectInLean.Model.Val.unit))); aw false r true cv 0 rev true ps [0, 1, 0] ws [CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit),
 CatsEffectInLean.Model.IO.ioCont (CatsEffectInLean.Model.Fn.user 69123256457),
 CatsEffectInLean.Model.IO.ioCont (CatsEffectInLean.Model.Fn.user 69123256457)] b CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit); status/runs/fins/rejected [(2, (2, (0, 0))), (3, (1, (1, 1))), (0, (0, (0, 0)))]
seed 11001308: s1 false, 2a at state (some 440), 2b false; halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.succeeded (CatsEffectInLean.Model.Val.unit))); aw true r true cv 1 rev true ps [0, 0, 1] ws [CatsEffectInLean.Model.IO.cede,
 CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2),
 CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit)] b CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2); status/runs/fins/rejected [(2, (2, (0, 0))), (2, (1, (0, 0))), (2, (1, (0, 1)))]
seed 11001617: s1 false, 2a at state (some 423), 2b false; halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.succeeded (CatsEffectInLean.Model.Val.unit))); aw false r true cv 0 rev true ps [0, 0, 1] ws [CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit),
 CatsEffectInLean.Model.IO.sleep 3,
 CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2)] b CatsEffectInLean.Model.IO.cede; status/runs/fins/rejected [(2, (2, (0, 0))), (3, (1, (1, 0))), (2, (1, (0, 1)))]
seed 11001833: s1 false, 2a at state (some 440), 2b false; halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.succeeded (CatsEffectInLean.Model.Val.unit))); aw false r true cv 0 rev true ps [0, 1, 0] ws [CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit),
 CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2),
 CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2)] b CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2); status/runs/fins/rejected [(2, (2, (0, 0))), (2, (1, (0, 1))), (3, (2, (1, 0)))]
seed 11001854: s1 false, 2a at state (some 428), 2b false; halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.succeeded (CatsEffectInLean.Model.Val.unit))); aw false r true cv 0 rev true ps [0, 1, 0] ws [CatsEffectInLean.Model.IO.cede,
 CatsEffectInLean.Model.IO.ioCont (CatsEffectInLean.Model.Fn.user 69123256457),
 CatsEffectInLean.Model.IO.sleep 100000] b CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2); status/runs/fins/rejected [(2, (2, (0, 0))), (3, (1, (1, 1))), (3, (1, (1, 0)))]
seed 11001911: s1 false, 2a at state (some 691), 2b false; halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.succeeded (CatsEffectInLean.Model.Val.unit))); aw false r true cv 0 rev false ps [0, 1, 0] ws [CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit),
 CatsEffectInLean.Model.IO.canceled,
 CatsEffectInLean.Model.IO.sleep 100000] b CatsEffectInLean.Model.IO.cede; status/runs/fins/rejected [(2, (4, (0, 0))), (3, (8, (8, 1))), (3, (1, (1, 0)))]
seed 11002002: s1 false, 2a at state (some 461), 2b false; halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.succeeded (CatsEffectInLean.Model.Val.unit))); aw true r true cv 1 rev false ps [0, 0, 1] ws [CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit),
 CatsEffectInLean.Model.IO.uncancelable (CatsEffectInLean.Model.Fn.user 4),
 CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit)] b CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2); status/runs/fins/rejected [(2, (2, (0, 0))), (2, (2, (0, 0))), (2, (1, (0, 1)))]
seed 11002129: s1 false, 2a at state (some 436), 2b false; halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.canceled)); aw false r true cv 0 rev false ps [0, 0, 1] ws [CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit),
 CatsEffectInLean.Model.IO.error { code := 5, kind := CatsEffectInLean.Model.ErrKind.nonFatal },
 CatsEffectInLean.Model.IO.sleep 3] b CatsEffectInLean.Model.IO.canceled; status/runs/fins/rejected [(2, (2, (0, 0))), (2, (1, (0, 0))), (3, (1, (1, 1)))]
seed 11003169: s1 false, 2a at state (some 408), 2b false; halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.canceled)); aw true r true cv 1 rev true ps [0, 0, 1] ws [CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2),
 CatsEffectInLean.Model.IO.sleep 100000,
 CatsEffectInLean.Model.IO.sleep 3] b CatsEffectInLean.Model.IO.canceled; status/runs/fins/rejected [(2, (2, (0, 0))), (3, (1, (1, 0))), (3, (1, (1, 1)))]
seed 11003611: s1 false, 2a at state (some 450), 2b false; halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.canceled)); aw true r true cv 1 rev true ps [0, 1, 0] ws [CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2),
 CatsEffectInLean.Model.IO.sleep 3,
 CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit)] b CatsEffectInLean.Model.IO.uncancelable (CatsEffectInLean.Model.Fn.user 4); status/runs/fins/rejected [(2, (2, (0, 0))), (2, (1, (0, 1))), (2, (2, (0, 0)))]
seed 11003990: s1 false, 2a at state (some 433), 2b false; halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.succeeded (CatsEffectInLean.Model.Val.unit))); aw false r true cv 0 rev false ps [0, 0, 1] ws [CatsEffectInLean.Model.IO.error { code := 5, kind := CatsEffectInLean.Model.ErrKind.nonFatal },
 CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2),
 CatsEffectInLean.Model.IO.sleep 100000] b CatsEffectInLean.Model.IO.cede; status/runs/fins/rejected [(2, (2, (0, 0))), (2, (1, (0, 0))), (3, (1, (1, 1)))]
seed 11004466: s1 false, 2a at state (some 295), 2b false; halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.succeeded (CatsEffectInLean.Model.Val.unit))); aw true r true cv 0 rev false ps [0, 1] ws [CatsEffectInLean.Model.IO.error { code := 5, kind := CatsEffectInLean.Model.ErrKind.nonFatal },
 CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit)] b CatsEffectInLean.Model.IO.error { code := 5, kind := CatsEffectInLean.Model.ErrKind.nonFatal }; status/runs/fins/rejected [(2, (2, (0, 0))), (2, (1, (0, 1)))]
EXIT 0 TIME 1177s
```

## `supsmoke 6000 11000000 v0`

```
sched check (review batch 22, C3): 1365 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); 170 seeds with no preemption in them
v3.7.1: violations 1..6 = #[0, 13, 0, 0, 0, 0], 7 = 0, hypothesis failures 0, done 4903, blocked 755 (of 6000)
EXIT 1 TIME 1637s
```
