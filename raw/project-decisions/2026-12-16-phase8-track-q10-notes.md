# Phase 8 batch 8.15, track Q10: `std.Queue.twinSeq.finite` and ranking (notes)

Date: 2026-12-16. Branch `feat/proofs-q10` (base 95a3a5d). Source: decision 101, review batch 34 N1,
track Q9 notes.

## Task 1: `std.Queue.twinSeq.finite` (review 34 N1)

- New heavy registry row `std.Queue.twinSeq.finite`, **proven**.
- Statement `Props/Phase7/Queue.lean` `twinSeqFinite`: statement 6 (`twinSeq`) for the pairs
  `twinPairsFinite cap` = (`boundedConc cap`, `bounded cap`), (`droppingConc cap`, `dropping cap`).
  No bound on adds. All other quantifiers of `twinSeq` stay: all caps `2 ≤ cap < asyncLimit`, all
  scripts, all schedules, both directions.
- Why no bound: both sides of a pair refuse (bounded) or drop (dropping) an add at the same
  capacity `cap` (`Queue.scala:74-91`, `:93-99`, `:108-115`, `:196-210` at v3.7.1). The `intMax`
  bound of `twinSeqOrdinary` is needed only for the unbounded pair (`:101-106`).
- Theorem `QueueTwinSeqFinite.twinSeqFinite_proven : twinSeqFinite` (new heavy module
  `Proofs/Phase8/QueueTwinSeqFinite.lean`, 51 lines). The proof is the first two cases of
  `twinSeqOrdinary_proven`, which never used the bound: `sameResults_of` with `concQQ`/`asyncQQ`,
  `concProgress`/`asyncProgress`, equal specs by equal rules (`ruleOf (.bounded cap) = .block cap`
  for `cap ≠ 0`; the dropping rules are equal by `rfl`).
- Inventory: the 15 Queue rows of the bounded and dropping families name the new entry (the
  unbounded-only rows do not).

### Real library (before the proof)

`spikes/queue-twin-seq/QueueTwinSeqFiniteCheck.scala` (copy of the Q9 check without the unbounded
pair): caps 2, 3, 4, 7, 100, 65533; scripts: 1555 exhaustive (length ≤ 4), 3000 random (length
5..12, seed 101), 40 offer-heavy (10..2000 ops), 4 random long scripts (200000 ops, about 100000
adds each; the bounded side blocks when full, the dropping side drops and goes on), 2 alternating
scripts (100000 adds, each followed by a take or tryTake, so the queue holds at most one element
and every pair runs all adds). 55212 pairs.

- v3.7.1: FIFO 55212/55212, TestControl (3 seeds, result sets) 55212/55212, default runtime
  55212/55212 (0 pairs run again). `CHECK OK twinSeqFinite`.
- series/3.x `3.7.1-89-de84c01`: the same numbers, `CHECK OK twinSeqFinite`. The series/3.x head on
  2026-12-16 is `afba151`, 2 commits after `de84c01`; neither changes `std/` or `IOFiber.scala`, and
  `Queue.scala` is unchanged from v3.7.1 to `afba151` (`git diff --stat`).
- Gotcha: scripts of 1000000 ops ran out of heap (14 GB) in `TestControl`; 200000 ops work.
- Limit: the real check reaches about 10^5 adds per run, not 2^31. The proof covers all scripts.
  The Async side counts with `Long` (`UnsafeBounded` `head`/`tail`, `Queue.scala:1019-1021`), so no
  `Int` overflow can make the twins differ at 2^31 adds.

## Task 2: ranking of the open rows for the Q6–Q9 tools

The tools: `QueueConcCore.outcomes_of_child` (coupling for `rootIO k [s] [] (.join [0])`, generic
in the queue kind through `ChildI`), `MultiFiberProg.exists_obs_of_prog` with `QueueProg`
(progress), `MultiFiber.outcomes_of_spec`, family chains (`FamChain`, `FamFrame`, `fsym_run`).
What they need: fixed library code (no arbitrary user program), the Queue harness closures
(`QH`, Props/Phase7/Queue.lean), and one child fiber that the root joins.

Criteria: (a) value (twin or invariant above a docs sentence), (b) earlier evidence, (c) cost with
these tools. 93 open rows before this track (65 std, 28 core/kernel/laws).

| Rank | Rows | Why | Cost with Q6–Q9 tools |
|---|---|---|---|
| 1 | `std.Dequeue.queueTwin`, `std.Dequeue.seqSpec` | twin (Dequeue extends Queue, D:27); same one-child start-then-join shape | not one track: the Dequeue harness `DH` has other closure tags and forms than `QH` (`recON`, no `drainAgain`, no `unitK`, other cede chain); `QueueConcCore`, `QueueFam3`, `QueueSegs` are tied to `QH`. Both sides of the twin run in `DH`, so both need new child chains, root chains, a coupling instance and progress. Best route: make the core generic in the harness (closure tags as parameters), then port. Estimate: 3–5 tracks |
| 2 | `std.PQueue.seqSpec` | spec with a total order on offered values | rank 1 plus a binomial-heap invariant (`BinomialHeap.insert`, `take`) |
| 3 | `std.Queue.{Concurrent,Async}.{noLoss,noDup,fifo,noDeadlock,takerLiveness}` | undisputed invariants; qsmoke 0 violations | many children and cancel plans: the coupling must cover k live fibers on one queue, waiting takers/offerers (`Deferred`s), cancel during `poll`. Not a small step from the one-child core |
| 4 | `std.Dispatcher.futureHoldsResult` (suggested by decision 101) | docs promise (DP:62-66), twin `IO#unsafeToFutureCancelable` | not reachable: user programs `ws` are arbitrary IO (sleep, self-cancel, errors), n workers, a `Supervisor`; the claim needs a `SchedP` state invariant from cell 2 to the result promise across all interleavings. Family chains follow fixed code only |
| 5 | `std.Mutex.lock.{mutualExclusion,noDeadlock,semaphoreTwin}`, `std.Semaphore.{noLostPermit,noDeadlock,permit.atMostK,acquireN.fifo}`, `std.AtomicCell.*` | invariants and twins | many fibers with user code (`Use` lists); `MultiFiber` applies, but the invariant over arbitrary user programs is the open part |
| – | `std.Queue.twinSeq` | false in the model (unbounded pair, `intMax + 1` adds) | settled as far as the rules allow: refutation needs a reproducer with about 2^31 cells (about 48 GB); the ordinary-input rows `twinSeq.ordinary` and `twinSeq.finite` are proven |

Other open rows (MapRef, Hotswap, Supervisor, CountDownLatch, CyclicBarrier, core race/timeout,
parTraverseN, memoize, guarantee/bracket, laws) use other harnesses or arbitrary user code; the
Q6–Q9 tools do not reach them (ranks 5–9 of the track P ranking still apply).

Result: no open row is in reach of one track with these tools. No row moved to proven or refuted
in task 2. The registry notes of `std.Dequeue.queueTwin` and `std.Dispatcher.futureHoldsResult`
say why. No bug record (ids CE-0150..CE-0159 unused).

## Checks

All exit 0 on the branch (origin/main had no new commits): `lake build --wfail`,
`python3 scripts/check_forbidden.py`, `python3 scripts/check_wiki.py`,
`python3 scripts/check_inventory.py`, `lake exe audit` (132 entries, 11 proven, 28 refuted,
93 open), `bash scripts/test_audit.sh`, `python3 difftest/py/selftest.py`, `lake check`,
`python3 scripts/heavy_shards.py plan`, and `scripts/check_heavy_module.sh` on 29 heavy modules in
one call: `QueueTwinSeqFinite` and every heavy root that imports `Props/Phase7/Queue.lean` (the 9
Phase 7 Queue battery and witness modules, `SyncHandoff`, `MSymRun`, `JoinRoot`, the Q tower
`QueueChild` .. `QueueTwinSeqOrdinary`). Built in the sandbox, axioms checked, kernel replay OK.

## For the reviewer

- `twinSeqFinite` keeps every quantifier of `twinSeq` for the two pairs; it is not a weakening of
  `twinSeq` (that row stays open), it is the row that review 34 N1 asked for.
- Wrong-function test: as `twinSeqOrdinary` (`SameResults` asks for the same summary and the same
  trace; "always block" on both sides is excluded by the seqSpec rows).
