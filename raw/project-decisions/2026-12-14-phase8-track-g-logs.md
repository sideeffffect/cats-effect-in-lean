# Phase 8 batch 8.2, track G: tool output (2026-12-14)

Output lines of the track G tool runs (lean_exe in tools/, built at the track G head). Wall time and peak memory from /usr/bin/time -v. Notes: raw/project-decisions/2026-12-14-phase8-track-g-notes.md.

## latchsmoke 1500 2000000 (C4)

```
latchsmoke runs 1500 base 2000000
CDL stats v0 (hypFail, viol1 awaitNotEarly, viol2 noLostWakeup, viol3 releaseTotal, blocked, passed): (0, 0, 0, 0, 549, 316)
CDL awaitCompletes v0 (viol, done): (0, 951)
CDL noDeadlock v0 blocked: 0
CB stats12 v0 (hypFail, viol noEarlyTrip, viol exactGenerations, blocked, trips): (0, 0, 0, 608, 1055)
CB stats34 v0 (hypFail, viol cancelNoHang, viol cancelRemoved, app, canceled): (0, 0, 0, 749, 248)
CB shapes v0 (raceViol, removalViol, removalCanceled): (0, 0, 133)
CB awaitCompletes v0 (viol, done): (0, 869)
CB noDeadlock v0 blocked: 0
wrong functions: CDL v1 148 v2 251 v3 231 v8 829 v5 1500; CB v1 623 v4 583 v2 5 race v3 38 v5 1386 v6 1001
OK: no violation and no hypothesis failure (v0)
Elapsed (wall clock) time (h:mm:ss or m:ss): 2:17.67
Maximum resident set size (kbytes): 107172
```

## memosmoke 5000 2000000 150 (C4)

```
memosmoke schedules 5000 base 2000000 len 150
pure: done 5000 stuck(v0) 0 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
error: done 5000 stuck(v0) 0 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
canceled: done 4875 stuck(v0) 125 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
cede-pure: done 5000 stuck(v0) 0 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
sleep-pure: done 5000 stuck(v0) 0 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
cede-canceled: done 4949 stuck(v0) 51 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
unc-canceled: done 4930 stuck(v0) 70 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
newRef: done 5000 stuck(v0) 0 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
never: done 0 stuck(v0) 0 stuck(fixed twin) 0 getsAgree viol 0 maxCounter 1
wrong function pure: getsAgree viol 0 maxCounter 2
wrong function error: getsAgree viol 0 maxCounter 1
wrong function canceled: getsAgree viol 0 maxCounter 1
wrong function cede-pure: getsAgree viol 0 maxCounter 2
wrong function sleep-pure: getsAgree viol 0 maxCounter 2
wrong function cede-canceled: getsAgree viol 0 maxCounter 1
wrong function unc-canceled: getsAgree viol 0 maxCounter 1
wrong function newRef: getsAgree viol 5000 maxCounter 2
wrong function never: getsAgree viol 0 maxCounter 1
wrong function (get := fa): getsAgree viol 5000, maxCounter 2
OK: no new violation
Elapsed (wall clock) time (h:mm:ss or m:ss): 2:14.24
Maximum resident set size (kbytes): 29292
```

## bracketsmoke 100000 3000000 bodypoll (C5)

```
bracketsmoke runs 100000 base 3000000 mode bodypoll UserNoPoll(table) false
bodypoll: finalizer pool applies no poll true; body pool applies a poll (14 -> 15) true
bodypoll: distinct (g, a0, use/fa, rel/fin) inputs drawn: 528
(hypFail, done, violations, out of fuel, wrong-function breaks (every 10th run)): (0, 100000, 0, 0, 679)
OK: no violation
Elapsed (wall clock) time (h:mm:ss or m:ss): 3:39.68
Maximum resident set size (kbytes): 11204
```

## fatalsmoke 100000 0; fatalsmoke 10000 4294967000

```
fatalsmoke codes 100000 base 0
non-fatal codes x 2 kinds: 200000 checked, 0 fail
wrong function (kind fatal, CE-0004): 100000 checked, 0 pass (0 expected)
OK: the proof shape of v371_nonFatal holds for every code checked
fatalsmoke codes 10000 base 4294967000
non-fatal codes x 2 kinds: 20000 checked, 0 fail
wrong function (kind fatal, CE-0004): 10000 checked, 0 pass (0 expected)
OK: the proof shape of v371_nonFatal holds for every code checked
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:32.63
Maximum resident set size (kbytes): 9272
Elapsed (wall clock) time (h:mm:ss or m:ss): 0:03.17
Maximum resident set size (kbytes): 9268
```

## ressmoke 20000 5000000 1000 3

```
ressmoke runs 20000 base 5000000 samples3 1000 depth3 3; table progOK true
parts 1/2: distinct (qa, f, viaParent) inputs: 242 of 242
parts 1/2 (done use, viol use, done flatMap, viol flatMap, not finished, wrong use breaks, wrong flatMap breaks (every 10th)): (20000, 0, 20000, 0, 0, 1677, 1000)
part 3 (premise false, holds, violation, inconclusive, hypFail): [800, 187, 0, 13, 0]
part 3 wrong function overMasked (premise false, holds, violation, inconclusive, hypFail): [800, 0, 187, 13, 0] (violation > 0 expected)
OK: no violation
Elapsed (wall clock) time (h:mm:ss or m:ss): 43:36.17
Maximum resident set size (kbytes): 12128
```

## mrsmoke 30000 7000000 3000

```
mrsmoke runs 30000 base 7000000 fuel 3000
seqSpec (out of domain, holds, violations, not stopped, wrong runs (every 5th), wrong breaks): (4014, 25986, 0, 0, 5242, 4234)
noLostUpdate (hypFail, holds, violations, not stopped, wrong breaks variant 150): (0, 30000, 0, 0, 51)
OK: no violation
Elapsed (wall clock) time (h:mm:ss or m:ss): 22:03.06
Maximum resident set size (kbytes): 16280
```

## twinsmoke 100 0 3

```
twinsmoke samples 100 base 0 depth 3 bound 3000
guaranteeIsGuaranteeCase: equal 96 different 0 inconclusive 4 hypFail 0
guaranteeIsGuaranteeCase wrong function: equal 3 different 7 inconclusive 0 hypFail 0 (different > 0 expected)
bracketFullIsKernelDefaultPureUse: equal 90 different 0 inconclusive 10 hypFail 0
bracketFullIsKernelDefaultPureUse wrong function: equal 9 different 1 inconclusive 0 hypFail 0 (different > 0 expected)
OK: no difference
```

## twinsmoke 400 5000 2

```
twinsmoke samples 400 base 5000 depth 2 bound 3000
guaranteeIsGuaranteeCase: equal 393 different 0 inconclusive 7 hypFail 0
guaranteeIsGuaranteeCase wrong function: equal 13 different 26 inconclusive 1 hypFail 0 (different > 0 expected)
bracketFullIsKernelDefaultPureUse: equal 384 different 0 inconclusive 16 hypFail 0
bracketFullIsKernelDefaultPureUse wrong function: equal 37 different 3 inconclusive 0 hypFail 0 (different > 0 expected)
OK: no difference
Elapsed (wall clock) time (h:mm:ss or m:ss): 28:46.74
Maximum resident set size (kbytes): 13276
```

## twinsmoke 300 1000 3

```
twinsmoke samples 300 base 1000 depth 3 bound 3000
guaranteeIsGuaranteeCase: equal 274 different 0 inconclusive 26 hypFail 0
guaranteeIsGuaranteeCase wrong function: equal 14 different 12 inconclusive 4 hypFail 0 (different > 0 expected)
bracketFullIsKernelDefaultPureUse: equal 263 different 0 inconclusive 37 hypFail 0
bracketFullIsKernelDefaultPureUse wrong function: equal 21 different 3 inconclusive 6 hypFail 0 (different > 0 expected)
OK: no difference
Elapsed (wall clock) time (h:mm:ss or m:ss): 1:12:08
Maximum resident set size (kbytes): 13232
```
