# Phase 8 batch 8.14, track Q9: `std.Queue.twinSeq.ordinary` (notes)

Date: 2026-12-16. Branch `feat/queue-twinseq-ordinary-q9` (base 2a023c0). Source: review batch 33 N1,
decision 99, track Q8 notes.

## Result

- New heavy registry row `std.Queue.twinSeq.ordinary`, **proven**.
- Statement `Props/Phase7/Queue.lean` `twinSeqOrdinary`: `twinSeq` with one more hypothesis,
  `s.countP Op.adds ≤ intMax` (`Op.adds` = `offer` or `tryOffer`). All other quantifiers are the same
  (all caps `2 ≤ cap < asyncLimit`, all three pairs, both directions, all schedules).
- Theorem `QueueTwinSeqOrdinary.twinSeqOrdinary_proven : twinSeqOrdinary`. Axioms: `propext`,
  `Classical.choice`, `Quot.sound`.
- `std.Queue.twinSeq` stays `open` (false in the model, track Q8).

## Why this bound

- `unboundedForConcurrent` = `boundedForConcurrent(Int.MaxValue)` (`Queue.scala:101-103` at v3.7.1);
  `unbounded` for `Async` = `UnboundedAsyncQueue` (`:105-106`).
- `AbstractQueue#offer` adds only `if size < capacity` (`:405`), `tryOffer` the same (`:422`).
  The size before an add is at most the number of earlier adds. So with at most `intMax` adds, no
  add meets the bound: `specRun (block intMax) = specRun unbounded`
  (`QueueSpecSteps.specRun_block_eq_unbounded`, general form: `q.length + adds ≤ c`).
- `intMax + 1` adds is the input of `twinSeq_false_model`. So the bound is exact: it excludes only
  the `Int.MaxValue` capacity effect.
- `tryOffer` counts too: on a full `block intMax` queue it returns `false`, on `unbounded` `true`.

## The out lemma (track Q8 gap)

- Q8 said: `QQ` fixes only `events o.out`; `events` drops values that are not event values, so two
  traces with the same events can differ.
- Solution: the Q6/Q7 bookkeeping now reads the trace strictly. `QueueSpecSteps.evs out =
  out.reverse.map decEv`; `decEv` decodes an event value `(t, i, x)` and gives tag `8` to any other
  value. No spec event has tag 8 (`specRun_tag_lt`: all tags < 8).
- `evs_cons_ev` has the same shape as `events_cons_ev`, so the change in the core modules is a rename
  (`events` → `evs` in `BK`, `QQ`, `ChildI.ev`, `dOut`, `RC`, `RB`, `Run`, `Idle`, …). No proof changed
  its structure. About 50 lines in 7 files.
- `evs_inj`: `evs a = evs b` and no tag 8 → `a = b`. `events_of_evs`: `evs out = es`, no tag 8 →
  `events out = es`. `QueueConcCore.qq_seq` turns `QQ` into the `SeqSpec` conjunction, so
  `concSeqSpec_proven` and `asyncSeqSpec_proven` keep their types (`concQQ`, `asyncQQ` are the old
  proof bodies, now with `QQ` as the result).
- This is much cheaper than the Q8 plan (`H.out = enc es`, about 40 lemmas): the invariants already
  pass every out update through one lemma (`events_cons_ev`, `events_drainedOut`).

## Proof of the row

For a pair `(a, b)` and one direction: every run of `a` meets `QQ` (`concQQ` / `asyncQQ`); `b` has a
halting run with `QQ` (`concProgress` / `asyncProgress`, track Q8); the specs are equal (same rule for
the bounded and dropping pairs, `specRun_block_eq_unbounded` for the unbounded pair); `same_of_qq`
gives equal summaries and, by `evs_inj`, equal traces.

## Real library

`spikes/queue-twin-seq/QueueTwinSeqOrdinaryCheck.scala` (copy of the Q8 check with more scripts):
1555 exhaustive scripts of length ≤ 4, 3000 random scripts of length 5..12 (seed 99), 40 offer-heavy
scripts with 10..2000 ops (mostly `offer`, some `tryOffer`, `take`, `size`), caps 2, 3, 4, 65533 and
the unbounded pair: 41355 pairs.

- v3.7.1: FIFO 41355/41355, TestControl (3 seeds, result sets) 41355/41355, default runtime
  41355/41355 (79 pairs run again with a 5 s timeout). `CHECK OK twinSeqOrdinary`.
- series/3.x `3.7.1-89-de84c01`: FIFO 41355/41355, TestControl 41355/41355, default runtime
  41355/41355 (57 pairs run again with 5 s). `CHECK OK twinSeqOrdinary`.
- Gotcha: the first run used only the 200 ms timeout of the Q8 check and reported 94 default-runtime
  differences. All were runs cut by the timeout (CPU load from parallel Lean builds; the eager
  65533-cell buffer of the Async side): the shorter trace was a prefix of the other, and FIFO and
  TestControl agreed. The check now runs a differing pair again, alone, with a 5 s timeout.

## Checks

`scripts/check_heavy_module.sh` on the 8 new or changed heavy modules (`QueueConcCore`,
`QueueConcChild`, `QueueConcSpec`, `QueueAsyncSpec`, `QueueProgPos`, `QueueProg`, `QueueTwinSeq`,
`QueueTwinSeqOrdinary`): exit 0 (709 constants, 0 forbidden axiom uses, kernel replay OK). The first
try failed with "changed the work tree" because wiki files were edited during the sandboxed build:
do not edit the work tree while the check runs.

## For the reviewer

- The rename touches modules of two proven rows (`QueueConcCore`, `QueueConcChild`, `QueueConcSpec`,
  `QueueAsyncSpec`) and track Q8 (`QueueProgPos`, `QueueProg`). Their theorem types did not change.
- `Props/Phase7/Queue.lean` got two new definitions (`Op.adds`, `twinSeqOrdinary`); no existing
  definition changed. Heavy Phase 7 battery modules import this file, so CI rebuilds them.
- Wrong-function test: a side that drops one trace value, or that has another summary, breaks
  `SameResults` (the trace equality is exact). A model where both sides always block meets the
  statement; `concSeqSpec_proven` and `asyncSeqSpec_proven` exclude that (each run meets `specRun`).
