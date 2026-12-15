# Phase 8 batch 8.4, track S: tool outputs (2026-12-15)

Source: own runs of track S (decision 78). Binaries built from this branch. Do not edit.

## sup_v0

```
sched check (review batch 22, C3): 1365 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); 170 seeds with no preemption in them
v3.7.1: violations 1..6 = #[0, 0, 0, 0, 0, 0], 7 = 0, hypothesis failures 0, done 4903, blocked 755 (of 6000)
statement 2, first form (per child index, superseded; not a check): plain runs 13, keyed runs (part 1) 13

real	49m24,842s
user	49m19,852s
sys	0m2,282s
exit 0
```

## sup_find13

```
seed 11000055: s1 false, 2a (keyed) at state none, 2b false, old per-index 2a at state (some 433); halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.succeeded (CatsEffectInLean.Model.Val.unit))); aw false r true cv 1 rev true ps [0, 0, 1] ws [CatsEffectInLean.Model.IO.cede,
 CatsEffectInLean.Model.IO.ioCont (CatsEffectInLean.Model.Fn.user 69123256457),
 CatsEffectInLean.Model.IO.uncancelable (CatsEffectInLean.Model.Fn.user 4)] b CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit); status/runs/fins/rejected [(2, (2, (0, 0))), (3, (1, (1, 0))), (2, (1, (0, 1)))]; keyed calls (runsC, rejectedC) [(1, 0), (1, 0), (1, 0)]
seed 11000970: s1 false, 2a (keyed) at state none, 2b false, old per-index 2a at state (some 412); halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.succeeded (CatsEffectInLean.Model.Val.unit))); aw false r true cv 0 rev true ps [0, 1, 0] ws [CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit),
 CatsEffectInLean.Model.IO.ioCont (CatsEffectInLean.Model.Fn.user 69123256457),
 CatsEffectInLean.Model.IO.ioCont (CatsEffectInLean.Model.Fn.user 69123256457)] b CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit); status/runs/fins/rejected [(2, (2, (0, 0))), (3, (1, (1, 1))), (0, (0, (0, 0)))]; keyed calls (runsC, rejectedC) [(2, 0), (1, 0), (1, 0), (1, 0)]
seed 11001308: s1 false, 2a (keyed) at state none, 2b false, old per-index 2a at state (some 440); halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.succeeded (CatsEffectInLean.Model.Val.unit))); aw true r true cv 1 rev true ps [0, 0, 1] ws [CatsEffectInLean.Model.IO.cede,
 CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2),
 CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit)] b CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2); status/runs/fins/rejected [(2, (2, (0, 0))), (2, (1, (0, 0))), (2, (1, (0, 1)))]; keyed calls (runsC, rejectedC) [(2, 0), (1, 0), (1, 0), (0, 1)]
seed 11001617: s1 false, 2a (keyed) at state none, 2b false, old per-index 2a at state (some 423); halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.succeeded (CatsEffectInLean.Model.Val.unit))); aw false r true cv 0 rev true ps [0, 0, 1] ws [CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit),
 CatsEffectInLean.Model.IO.sleep 3,
 CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2)] b CatsEffectInLean.Model.IO.cede; status/runs/fins/rejected [(2, (2, (0, 0))), (3, (1, (1, 0))), (2, (1, (0, 1)))]; keyed calls (runsC, rejectedC) [(2, 0), (1, 0), (1, 0), (0, 1)]
seed 11001833: s1 false, 2a (keyed) at state none, 2b false, old per-index 2a at state (some 440); halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.succeeded (CatsEffectInLean.Model.Val.unit))); aw false r true cv 0 rev true ps [0, 1, 0] ws [CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit),
 CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2),
 CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2)] b CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2); status/runs/fins/rejected [(2, (2, (0, 0))), (2, (1, (0, 1))), (3, (2, (1, 0)))]; keyed calls (runsC, rejectedC) [(2, 0), (1, 0), (1, 0), (0, 1)]
seed 11001854: s1 false, 2a (keyed) at state none, 2b false, old per-index 2a at state (some 428); halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.succeeded (CatsEffectInLean.Model.Val.unit))); aw false r true cv 0 rev true ps [0, 1, 0] ws [CatsEffectInLean.Model.IO.cede,
 CatsEffectInLean.Model.IO.ioCont (CatsEffectInLean.Model.Fn.user 69123256457),
 CatsEffectInLean.Model.IO.sleep 100000] b CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2); status/runs/fins/rejected [(2, (2, (0, 0))), (3, (1, (1, 1))), (3, (1, (1, 0)))]; keyed calls (runsC, rejectedC) [(2, 0), (1, 0), (1, 0), (0, 1)]
seed 11001911: s1 false, 2a (keyed) at state none, 2b false, old per-index 2a at state (some 691); halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.succeeded (CatsEffectInLean.Model.Val.unit))); aw false r true cv 0 rev false ps [0, 1, 0] ws [CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit),
 CatsEffectInLean.Model.IO.canceled,
 CatsEffectInLean.Model.IO.sleep 100000] b CatsEffectInLean.Model.IO.cede; status/runs/fins/rejected [(2, (4, (0, 0))), (3, (8, (8, 1))), (3, (1, (1, 0)))]; keyed calls (runsC, rejectedC) [(2, 0), (1, 0), (2, 0), (0, 1)]
seed 11002002: s1 false, 2a (keyed) at state none, 2b false, old per-index 2a at state (some 461); halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.succeeded (CatsEffectInLean.Model.Val.unit))); aw true r true cv 1 rev false ps [0, 0, 1] ws [CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit),
 CatsEffectInLean.Model.IO.uncancelable (CatsEffectInLean.Model.Fn.user 4),
 CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit)] b CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2); status/runs/fins/rejected [(2, (2, (0, 0))), (2, (2, (0, 0))), (2, (1, (0, 1)))]; keyed calls (runsC, rejectedC) [(2, 0), (1, 0), (2, 0), (0, 1)]
seed 11002129: s1 false, 2a (keyed) at state none, 2b false, old per-index 2a at state (some 436); halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.canceled)); aw false r true cv 0 rev false ps [0, 0, 1] ws [CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit),
 CatsEffectInLean.Model.IO.error { code := 5, kind := CatsEffectInLean.Model.ErrKind.nonFatal },
 CatsEffectInLean.Model.IO.sleep 3] b CatsEffectInLean.Model.IO.canceled; status/runs/fins/rejected [(2, (2, (0, 0))), (2, (1, (0, 0))), (3, (1, (1, 1)))]; keyed calls (runsC, rejectedC) [(1, 0), (1, 0), (0, 0)]
seed 11003169: s1 false, 2a (keyed) at state none, 2b false, old per-index 2a at state (some 408); halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.canceled)); aw true r true cv 1 rev true ps [0, 0, 1] ws [CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2),
 CatsEffectInLean.Model.IO.sleep 100000,
 CatsEffectInLean.Model.IO.sleep 3] b CatsEffectInLean.Model.IO.canceled; status/runs/fins/rejected [(2, (2, (0, 0))), (3, (1, (1, 0))), (3, (1, (1, 1)))]; keyed calls (runsC, rejectedC) [(1, 0), (0, 0), (0, 0)]
seed 11003611: s1 false, 2a (keyed) at state none, 2b false, old per-index 2a at state (some 450); halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.canceled)); aw true r true cv 1 rev true ps [0, 1, 0] ws [CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2),
 CatsEffectInLean.Model.IO.sleep 3,
 CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit)] b CatsEffectInLean.Model.IO.uncancelable (CatsEffectInLean.Model.Fn.user 4); status/runs/fins/rejected [(2, (2, (0, 0))), (2, (1, (0, 1))), (2, (2, (0, 0)))]; keyed calls (runsC, rejectedC) [(1, 0), (1, 0), (0, 1)]
seed 11003990: s1 false, 2a (keyed) at state none, 2b false, old per-index 2a at state (some 433); halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.succeeded (CatsEffectInLean.Model.Val.unit))); aw false r true cv 0 rev false ps [0, 0, 1] ws [CatsEffectInLean.Model.IO.error { code := 5, kind := CatsEffectInLean.Model.ErrKind.nonFatal },
 CatsEffectInLean.Model.IO.flatMap (CatsEffectInLean.Model.IO.cede) (CatsEffectInLean.Model.Fn.user 2),
 CatsEffectInLean.Model.IO.sleep 100000] b CatsEffectInLean.Model.IO.cede; status/runs/fins/rejected [(2, (2, (0, 0))), (2, (1, (0, 0))), (3, (1, (1, 1)))]; keyed calls (runsC, rejectedC) [(1, 0), (1, 0), (0, 1)]
seed 11004466: s1 false, 2a (keyed) at state none, 2b false, old per-index 2a at state (some 295); halt some (CatsEffectInLean.Model.Summary.done (CatsEffectInLean.Model.Outcome.succeeded (CatsEffectInLean.Model.Val.unit))); aw true r true cv 0 rev false ps [0, 1] ws [CatsEffectInLean.Model.IO.error { code := 5, kind := CatsEffectInLean.Model.ErrKind.nonFatal },
 CatsEffectInLean.Model.IO.pure (CatsEffectInLean.Model.Val.unit)] b CatsEffectInLean.Model.IO.error { code := 5, kind := CatsEffectInLean.Model.ErrKind.nonFatal }; status/runs/fins/rejected [(2, (2, (0, 0))), (2, (1, (0, 1)))]; keyed calls (runsC, rejectedC) [(2, 0), (1, 0), (0, 1)]
```

## disp_v0

```
sched check (review batch 23, C3): 781 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 127); 575 seeds with no preemption in them; 1188 seeds with two preemptions in a row (old draw: 0)
input check runsOnce: required (par, aw, n) [(seq, aw false, n 1), (seq, aw true, n 1), (par, aw false, n 1), (par, aw true, n 1), (par, aw false, n 2), (par, aw true, n 2)]; missing []; cases with k > 1 664, concurrent submitter 409, late submitter 415, a cancel 304, unsafeRunAndForget 701 (of 1000)
input check awaitDrains: required (par, aw, n) [(seq, aw true, n 1), (par, aw true, n 1), (par, aw true, n 2)]; missing []; cases with k > 1 666, concurrent submitter 0, late submitter 0, a cancel 0, unsafeRunAndForget 704 (of 1000)
input check noLostSubmission: required (par, aw, n) [(seq, aw true, n 1), (par, aw true, n 1), (par, aw true, n 2)]; missing []; cases with k > 1 669, concurrent submitter 669, late submitter 0, a cancel 0, unsafeRunAndForget 702 (of 1000)
input check closedRejects: required (par, aw, n) [(seq, aw false, n 1), (seq, aw true, n 1), (par, aw false, n 1), (par, aw true, n 1), (par, aw false, n 2), (par, aw true, n 2)]; missing []; cases with k > 1 666, concurrent submitter 412, late submitter 428, a cancel 306, unsafeRunAndForget 702 (of 1000)
input check seqFifo: required (par, aw, n) [(seq, aw false, n 1), (seq, aw true, n 1)]; missing []; cases with k > 1 662, concurrent submitter 0, late submitter 0, a cancel 0, unsafeRunAndForget 705 (of 1000)
input check cancels: required (par, aw, n) [(seq, aw false, n 1), (par, aw false, n 1), (par, aw false, n 2)]; missing []; cases with k > 1 667, concurrent submitter 0, late submitter 0, a cancel 0, unsafeRunAndForget 710 (of 1000)
input check noDeadlock: required (par, aw, n) [(seq, aw false, n 1), (seq, aw true, n 1), (par, aw false, n 1), (par, aw true, n 1), (par, aw false, n 2), (par, aw true, n 2)]; missing []; cases with k > 1 675, concurrent submitter 0, late submitter 0, a cancel 290, unsafeRunAndForget 703 (of 1000)
input check cancelStops: required (par, aw, n) [(par, aw false, n 1), (par, aw true, n 1), (par, aw false, n 2), (par, aw true, n 2)]; missing []; cases with k > 1 660, concurrent submitter 0, late submitter 0, a cancel 0, unsafeRunAndForget 0 (of 1000)
runsOnce v0: runs 1000 hypFail 0 done 929 violations 0
awaitDrains v0: runs 1000 hypFail 0 done 1000 violations 415
awaitDrains v31: runs 1000 hypFail 0 done 1000 violations 0
noLostSubmission v0: runs 1000 hypFail 0 done 888 violations 407
noLostSubmission v32: runs 1000 hypFail 0 done 888 violations 0
closedRejects v0: runs 1000 hypFail 0 done 934 violations 0
seqFifo v0: runs 1000 hypFail 0 done 854 violations 0
cancels v0: runs 1000 hypFail 0 done 1000 violations 0
noDeadlock v0: runs 1000 hypFail 0 done 1000 violations 0
cancelStops v0: runs 1000 hypFail 0 done 1000 violations 0

real	33m51,484s
user	33m48,401s
sys	0m1,288s
exit 0
```

## disp_var

```
sched check (review batch 23, C3): 781 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 127); 575 seeds with no preemption in them; 1188 seeds with two preemptions in a row (old draw: 0)
input check runsOnce: required (par, aw, n) [(seq, aw false, n 1), (seq, aw true, n 1), (par, aw false, n 1), (par, aw true, n 1), (par, aw false, n 2), (par, aw true, n 2)]; missing []; cases with k > 1 67, concurrent submitter 32, late submitter 39, a cancel 27, unsafeRunAndForget 70 (of 100)
input check awaitDrains: required (par, aw, n) [(seq, aw true, n 1), (par, aw true, n 1), (par, aw true, n 2)]; missing []; cases with k > 1 67, concurrent submitter 0, late submitter 0, a cancel 0, unsafeRunAndForget 72 (of 100)
input check noLostSubmission: required (par, aw, n) [(seq, aw true, n 1), (par, aw true, n 1), (par, aw true, n 2)]; missing []; cases with k > 1 67, concurrent submitter 67, late submitter 0, a cancel 0, unsafeRunAndForget 73 (of 100)
input check closedRejects: required (par, aw, n) [(seq, aw false, n 1), (seq, aw true, n 1), (par, aw false, n 1), (par, aw true, n 1), (par, aw false, n 2), (par, aw true, n 2)]; missing []; cases with k > 1 65, concurrent submitter 33, late submitter 44, a cancel 32, unsafeRunAndForget 71 (of 100)
input check seqFifo: required (par, aw, n) [(seq, aw false, n 1), (seq, aw true, n 1)]; missing []; cases with k > 1 69, concurrent submitter 0, late submitter 0, a cancel 0, unsafeRunAndForget 72 (of 100)
input check cancels: required (par, aw, n) [(seq, aw false, n 1), (par, aw false, n 1), (par, aw false, n 2)]; missing []; cases with k > 1 66, concurrent submitter 0, late submitter 0, a cancel 0, unsafeRunAndForget 69 (of 100)
input check noDeadlock: required (par, aw, n) [(seq, aw false, n 1), (seq, aw true, n 1), (par, aw false, n 1), (par, aw true, n 1), (par, aw false, n 2), (par, aw true, n 2)]; missing []; cases with k > 1 66, concurrent submitter 0, late submitter 0, a cancel 28, unsafeRunAndForget 69 (of 100)
input check cancelStops: required (par, aw, n) [(par, aw false, n 1), (par, aw true, n 1), (par, aw false, n 2), (par, aw true, n 2)]; missing []; cases with k > 1 65, concurrent submitter 0, late submitter 0, a cancel 0, unsafeRunAndForget 0 (of 100)
runsOnce v0: runs 100 hypFail 0 done 93 violations 0
runsOnce v4: runs 100 hypFail 0 done 92 violations 25
runsOnce v12: runs 100 hypFail 0 done 93 violations 21
awaitDrains v0: runs 100 hypFail 0 done 100 violations 44
awaitDrains v31: runs 100 hypFail 0 done 100 violations 0
awaitDrains v1: runs 100 hypFail 0 done 100 violations 83
awaitDrains v3: runs 100 hypFail 0 done 100 violations 100
awaitDrains v9: runs 100 hypFail 0 done 100 violations 85
awaitDrains v11: runs 100 hypFail 0 done 100 violations 100
awaitDrains v13: runs 100 hypFail 0 done 100 violations 100
awaitDrains v16: runs 100 hypFail 0 done 100 violations 84
noLostSubmission v0: runs 100 hypFail 0 done 89 violations 41
noLostSubmission v32: runs 100 hypFail 0 done 89 violations 0
closedRejects v0: runs 100 hypFail 0 done 96 violations 0
closedRejects v19: runs 100 hypFail 0 done 96 violations 42
closedRejects v15: runs 100 hypFail 0 done 58 violations 0
seqFifo v0: runs 100 hypFail 0 done 86 violations 0
seqFifo v18: runs 100 hypFail 0 done 95 violations 13
cancels v0: runs 100 hypFail 0 done 100 violations 0
cancels v20: runs 100 hypFail 0 done 100 violations 80
noDeadlock v0: runs 100 hypFail 0 done 100 violations 0
noDeadlock v2: runs 100 hypFail 0 done 27 violations 73
noDeadlock v6: runs 100 hypFail 0 done 72 violations 28
noDeadlock v10: runs 100 hypFail 0 done 31 violations 69
noDeadlock v14: runs 100 hypFail 0 done 0 violations 100
noDeadlock v15: runs 100 hypFail 0 done 61 violations 39
cancelStops v0: runs 100 hypFail 0 done 100 violations 0
cancelStops v5: runs 100 hypFail 0 done 100 violations 49
cancelStops v7: runs 100 hypFail 0 done 100 violations 49

real	9m11,396s
user	9m10,346s
sys	0m0,497s
exit 0
```

## hs_v0

```
sched check (review batch 22, C3): 1365 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); 170 seeds with no preemption in them
input check (track S): over 3000 general inputs: 3000 distinct 9-tuples of user programs (old draw: 128), 4 of 4 kinds, 64 of 64 (as[0], bs[0]) pairs; 998 with 2 fiber scripts, 1500 with a cancel, 1999 with late ops
v3.7.1: violations 1..6 = #[0, 0, 0, 15, 0, 0] (statement 4 = CE-0100), hypothesis failures 0 (of 400 per family)

real	28m36,069s
user	28m22,234s
sys	0m11,936s
exit 0
```

## hs_var

```
sched check (review batch 22, C3): 1365 distinct preemption patterns in the first 12 choices over 5000 seeds (old draw: 4); 170 seeds with no preemption in them
input check (track S): over 3000 general inputs: 3000 distinct 9-tuples of user programs (old draw: 128), 4 of 4 kinds, 64 of 64 (as[0], bs[0]) pairs; 998 with 2 fiber scripts, 1500 with a cancel, 1999 with late ops
variant 11 (runs 200, base 13000000): violations 1..6 = #[0, 0, 0, 6, 0, 0]
variant 19 (runs 200, base 13000000): violations 1..6 = #[0, 0, 1, 1, 0, 0]

real	32m7,127s
user	31m41,397s
sys	0m12,242s
exit 0
```

## Kernel builds

```
SupervisorWitness: Build completed successfully (17 jobs).
SupervisorWitness: 	Elapsed (wall clock) time (h:mm:ss or m:ss): 4:50.60
SupervisorWitness: 	Maximum resident set size (kbytes): 2536196
SupervisorRestartWitness: Build completed successfully (18 jobs).
SupervisorRestartWitness: 	Elapsed (wall clock) time (h:mm:ss or m:ss): 2:05.07
SupervisorRestartWitness: 	Maximum resident set size (kbytes): 4997656
```
