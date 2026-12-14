# Review batch 20 notes (2026-12-14)

Source: review/2026-12-14-review-batch-20.md (independent reviewer; reading only; ran only read-only `gh` on this repository and on `typelevel/cats-effect` (#2920, #2901, #4116), `git log`/`git show` in the Cats Effect checkout, and `python3 scripts/check_wiki.py`). Reviewed commit `039be08` (tracks D and M of Phase 7 batch 7.4, and C2–C5 of review batch 19). Do not edit.

- 18 entries: 18 FAITHFUL. Track D: 12 open statements, 3 refuted (CE-0120 `tryOfferFrontN.atFront`; CE-0121 `Dequeue.noLoss`, `PQueue.noLoss`). Track M: 2 open, 1 refuted (CE-0130 `access.keyIndependent`). Low strength: `std.Dequeue.queueTwin`.
- Batteries complete: Dequeue 58, PQueue 30, MapRef 86, all kernel (`HeavyProofs`).
- C2–C5 of review batch 19: all closed (C2 by a closed-state certificate, `AtomicCellTwin.twin_oneSided`; N1 of batch 19 too).
- Blockers: none. Gate batch 7.4: PASS on condition C1 (CI green on `039be08`, run `49255562424`, incl. heavy-proofs; `pending` at review time).
- Flag 1 (`noLossNoTakeN`): justified as a companion, not required by the ordinary-inputs rule (`tryTake*N` with a cancel is ordinary). Stated honestly next to the refuted statement (registry, wiki, yaml).
- Flag 2 (CE-0121): refutation sound. `maybe_intended: Unlikely` is too strong: `tryTakeN` takes only `Monad[F]`; the Scaladoc calls it "simply recursively calling `tryTake`"; a non-blocking call can be masked whole. Extra loss only for callers that run it inside `poll`. Recommend priority low and "possible" (C2). No Lean fixed twin (decision 39): add one (C2); precedent CE-0003 allows reading for the gate. `Queue.unbounded` gap: C6.
- Flag 3 (CE-0120): Scaladoc reading correct ("@param list the elements to be put at the front"); fixed twin 50 checked.
- Flag 4 (CE-0130): deliberate behaviour. History: PR #2901 discussion, commit `5d95d65ffa` "Relax LensRef constraints" removed the per-key check `lensGet(a) eq snapshotB`, PR #4116 carried the relaxed rule to `MapRef`. The refutation stays (it refutes the current Scaladoc), but record CE-0130 as a doc gap of deliberate behaviour (kind `doc`, `semantics.md`); do not count it as a library bug (C4).
- Flag 5 (identity model exact up to 4 keys): no statement narrowed. Identity matters only for the `access` setter after a write in its window; the `seqSpec` domain writes a different value (new object in Scala too), `None` writes are `removed` in both, `noLostUpdate` has no `access`.
- Flag 6: MapRef big difftest binary before variant 150: no impact (diff of `d6b4389`: the `vv ≠ 150` terms are unchanged). `maxHeartbeats 0`: allowed, CI time only. pqueue name base: names only.
- Flag 7: self-test time is a note only; the 60 s limit is a CI gate (user decision).
- `queueTwin`: the statement has no variant, so `dqTwin_wrong` is a one-run comparison, not a refutation. Same gap as `implTwin` (review 19 C2). C3: `DqQueueTwinV v` and a kernel refutation of a one-sided variant.
- Inventory: `deferred:` exclusion of `std.MapRef.mapRefInvariant`, `MapRefInvariant.imap` does not apply ("no statement uses it" is not a reason); set `todo` (C5).
- Rule (repeat of batch 19): every twin statement needs a variant parameter and a kernel refutation of a one-sided wrong function; a one-run comparison is not enough.
- Rule: before a refutation becomes a bug record, check the upstream history of the code (`git log -S` on the changed lines). A deliberate change (here `5d95d65ffa`) makes the record a doc gap, not a bug.
