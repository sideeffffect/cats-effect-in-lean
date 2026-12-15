# Phase 8 batch 8.6, track Q continuation: child side probe (2026-12-15)

Source: own experiments of the track Q agent (scratch files, not committed).

## Result: hard blocker for a free capacity

- Child `offer x` on `boundedConc 1` (object `QueueConcurrent.objId .bounded 1 0`, empty
  queue) with a free frame (free root fiber entry, free child callbacks and resume tag, free heap
  except `refs`) runs by `msym_run` in 9 `MStep`s: events `offerStart (6, 0, x)` and
  `offered (0, 0, x)`, `refs[0]` becomes `State([x], 1, [], [])`, `deferreds` gets one new cell
  (`offer` allocates its `Deferred` first, `Q:395`). It stops at the free script tail `rest`, as
  wanted for a boundary family.
- Needed simp lemma: `Codec.unlistV_listV` (now in `queueProfile.simpExtra`); without it the run
  stops at `unlistV (listV rest)`.
- The same run with a free capacity `cap` (hypothesis `0 < cap`) did not finish: after 6 min the
  Lean process had 33 GB resident and was stopped (exit 143). This broke the 20 GB rule once; no
  other process was affected. Cause (likely): the object id `2 * valToNat (cloVal 50 100 [nat k,
  nat cap, ref 0]) + 1` has a free `cap`, so `Obj.ofId?` and `famOf` (decoding by `cloOfId`)
  cannot reduce, and kernel `whnf` unfolds the pairing arithmetic.
- Needed for `std.Queue.Concurrent.seqSpec` (all `cap`): an abstract decoder for queue objects in
  the symbolic run (as `decM` / `decB` for Mutex and Bracket in `SymRun.Ctx`), with the equation
  `Obj.ofId? (objId k cap s) = some (.abs k cap s)` as a hypothesis, and an equality proof that
  the real decoder satisfies it. `famOf` needs the same.

## Child side facts for the coupling invariant

- While the child runs its script without blocking, it writes only `refs` (the queue state),
  `deferreds` (one new cell per `offer` and `take`) and `out`. The root writes only `conts`,
  `handles`, its own fiber entry and the child's callback list (at `joinReg`), and `out` only after
  the join. So `out` = child events before `joined`.
- A blocking `take` or `offer` appends a cont cell and a handle; after that the child never runs
  again (one script, nobody completes its `Deferred`).
- From the init state with `k = boundedConc 1`, `s = []`, the whole heap is concrete: the exact
  outcome set is also available by the existing certificate method (`Proofs/Lemmas/CertP.lean`,
  `outcomesP_iff_of_cert`), so a single concrete instance does not need a `Spec`.
