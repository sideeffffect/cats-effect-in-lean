# Review batch 20 (2026-12-14): Phase 7 batch 7.4 gate (tracks D and M)

Reviewer: independent agent. It did not write the code. It read the Lean source (mirrors, Props, registry entries, refutations, witness and battery modules), the bug records and reproducers, the inventory diff, the raw notes, the wiki and the Scala source at `v3.7.1` (`~/Projects/cats-effect`, read only, HEAD not changed). It did not run a build, Lean, a test, sbt or a difftest. It ran only read-only `gh` (`gh run view`/`list` on this repository; `gh issue view 2920`, `gh pr view 2901`, `gh pr view 4116`, `gh pr diff 2901` on `typelevel/cats-effect`), `git log`/`git show` in the Cats Effect checkout, and `python3 scripts/check_wiki.py`.
Reviewed commit: `039be08` (`origin/main`). Range: `6b43a29..039be08` (track D, track M, track M part 1 = C2–C5 of review batch 19).
Rubric: `AGENTS.md` section 5 (MIRROR, PROPERTY, SETTLED, wrong-function test; when unsure, the answer is no); decisions 39, 58, 63, 69, 70, 71; the batch 7.3 gate report (review batch 19).
Abbreviations: `D` = `std/shared/src/main/scala/cats/effect/std/Dequeue.scala`, `P` = `.../std/PQueue.scala`, `QS` = `.../std/QueueSource.scala`, `MR` = `.../std/MapRef.scala`, `K/Ref` = `kernel/shared/src/main/scala/cats/effect/kernel/Ref.scala`, all at `v3.7.1`.

## Summary

| # | Entry | Status | MIRROR | PROPERTY | SETTLED | Wrong function (file, declaration) | Verdict |
|---|---|---|---|---|---|---|---|
| 1 | `std.Dequeue.seqSpec` | open | yes | yes | open | battery 58 rows (`DequeueBattery{A,B}.all_checks`) | FAITHFUL (statement) |
| 2 | `std.Dequeue.tryOfferFrontN.atFront` | refuted (CE-0120) | yes | yes | yes | fixed twin 50 meets it (`DequeueFrontNFixed.fixed_frontN_0..4`) | FAITHFUL |
| 3 | `std.Dequeue.noLoss` | refuted (CE-0121) | yes | yes | yes | `dqNoLoss_wrong` (takeFront doubles); fixed twin: Scala control only (C2) | FAITHFUL |
| 4 | `std.Dequeue.noLossNoTakeN` | open | yes | yes | open | `dqNoLossNoTakeN_wrong` (takeFront doubles) | FAITHFUL (statement) |
| 5 | `std.Dequeue.noDup` | open | yes | yes | open | `dqNoDup_wrong` (offerBack doubles) | FAITHFUL (statement) |
| 6 | `std.Dequeue.fifo` | open | yes | yes | open | `dqFifo_wrong` (offerBack doubles) | FAITHFUL (statement) |
| 7 | `std.Dequeue.noDeadlock` | open | yes | yes | open | `dqNoDeadlock_wrong` (bounded hangs) | FAITHFUL (statement) |
| 8 | `std.Dequeue.takerLiveness` | open | yes | yes | open | `dqLive_wrong` (offerBack drops) | FAITHFUL (statement) |
| 9 | `std.Dequeue.queueTwin` | open | yes | yes | open | `dqTwin_wrong` is a one-run comparison, not `¬` statement (C3) | FAITHFUL (statement, low strength) |
| 10 | `std.PQueue.seqSpec` | open | yes | yes | open | battery 30 rows (`DequeueBatteryC.all_checks`) | FAITHFUL (statement) |
| 11 | `std.PQueue.noLoss` | refuted (CE-0121) | yes | yes | yes | `pqNoLoss_wrong` (take doubles); fixed twin: Scala control only (C2) | FAITHFUL |
| 12 | `std.PQueue.noLossNoTakeN` | open | yes | yes | open | `pqNoLossNoTakeN_wrong` (take doubles) | FAITHFUL (statement) |
| 13 | `std.PQueue.noDup` | open | yes | yes | open | `pqNoDup_wrong` (offer doubles) | FAITHFUL (statement) |
| 14 | `std.PQueue.noDeadlock` | open | yes | yes | open | `pqNoDeadlock_wrong` (bounded hangs) | FAITHFUL (statement) |
| 15 | `std.PQueue.takerLiveness` | open | yes | yes | open | `pqLive_wrong` (offer drops) | FAITHFUL (statement) |
| 16 | `std.MapRef.seqSpec` | open | yes | yes | open | battery 86 rows (`MapRefBattery{A,B}`) | FAITHFUL (statement) |
| 17 | `std.MapRef.access.keyIndependent` | refuted (CE-0130) | yes | yes (doc text + twin) | yes | `chm_meets`, `sharded2_meets` (real twins meet it) | FAITHFUL; CE-0130 is deliberate behaviour with a doc gap (C4) |
| 18 | `std.MapRef.noLostUpdate` | open | yes | yes | open | `nlu_split_chm`, `nlu_split_single` (variant 150) | FAITHFUL (statement) |

Proven / refuted / open: 0 / 4 / 14. Counted (FAITHFUL): 0 / 4 / 14.
Batteries (decision 63): Dequeue 58 of 58, PQueue 30 of 30, MapRef 86 (81 meaningful variants, variant 151, 3 one-sided), all kernel runs in `HeavyProofs`.
C2–C5 of review batch 19: all closed (section 9).
Blockers: none. Conditions: C1–C6. Gate batch 7.4: **PASS, on condition C1** (CI). C2–C6 must be done before the Phase 7 gate.

---

## 1. Track D mirror (`Std/Dequeue.lean`, `Std/PQueue.lean`)

- `BoundedDequeue._offer`, `_tryOffer`, `_take`, `_tryTake`, `reverse` (`D:140-250`): I compared the `_take` branches (`D:202-236`: `queue.nonEmpty && offerers.isEmpty`, then `queue.nonEmpty` with an offerer release, then the await with `cleanup` and `notifyNextTaker`). The mirror closures (`DL.takeK`, the `modify` thunk, `cleanup`) cite the same lines in the same order. The header note on `_take` (no `size - 1 < capacity` check, unlike `Queue`) is correct.
- `_tryTakeN` (`D:359-377`) and `_tryOfferN` (`D:492-500`): the loop has no mask; the recursion of `_tryOfferN` calls the public `tryOfferN(t)` (`D:497`). The mirror keeps both facts.
- `PQueueImpl.take` (`P:118-156`): no `notifyNextTaker`; `await = (poll(taker.get) *> poll(take)).onCancel(cleanup.flatten)`. `tryTakeN` = `QueueSource.tryTakeN(maxN, tryTake)` (`P:233-234`, `QS:61-77`). The mirror matches.
- Difftest: 180,000 generated cases agree (min 62,707 per op over 3 seeds), 30 of 30 fixed cases. The model passed the 50,000-case rule before the statements.

MIRROR: yes for entries 1–15 (spot check plus difftest; I did not read every line of the 773 + 602 lines).

## 2. Track D statements (`Props/Phase7/Dequeue.lean`)

Harness: scripts in fibers, each op in `uncancelable(poll => poll(op).map(record))` (the `QueueSuite` pattern), cancel plans with `cede`s, mode `cancelAll` or `join`, drain with `tryTake(Front)`. All capacities (`bounded(0)` too), all `PChoice` schedules, every order `le` for `PQueue`. No user code (elements are data), so no `WellFormed` hypothesis is needed. Good.

1. **`dqSeqSpec`**: one fiber, every script, exact trace and summary of a sequential deque with the capacity rule. Hypothesis `SeqOp`: `tryOfferFrontN` only with `|l| ≤ 1`. That case is entry 2 (refuted), so the hypothesis removes only a known bug, and it is stated. Battery 58 rows. **FAITHFUL (statement).**
2. **`dqAtFront`**: see section 4.
3. **`dqNoLoss`**: see section 3.
4. **`dqNoLossNoTakeN`** (flag 1): see section 3.
5. **`dqNoDup`**: removed ⊆ offered (multiset), all modes and schedules. **FAITHFUL (statement).**
6. **`dqFifo`**: the `Queue` methods only, distinct elements; per consumer and producer, the removed elements are a sublist of the producer's offers. Promise `Queue.scala:31-33`. Restriction to the `Queue` methods is correct: front offers break FIFO on purpose. **FAITHFUL (statement).**
7. **`dqNoDeadlock`**: every stopped run ends `Succeeded(())`. "Factory hangs" breaks it. **FAITHFUL (statement).**
8. **`dqTakerLiveness`**: as track Q. Note: "factory hangs" meets it through `QuietBlock` (nothing offered); the chosen wrong function (`offerBack` drops) does not. **FAITHFUL (statement).**
9. **`dqQueueTwin`**: see section 5.
10. **`pqSeqSpec`**: hypothesis `TotalOrderOn le (offersOf s)` adds antisymmetry to the `Order` laws. Reason: `P:230-231` leaves the order of ties undefined, so a single sequential trace is not defined for distinct values with equal priority. The hypothesis narrows the statement (ties of distinct values are not covered); it is stated and has a reason. A stronger form would allow any least element at each take (N3). **FAITHFUL (statement).**
11–15. **`pqNoLoss`** (section 3), **`pqNoLossNoTakeN`**, **`pqNoDup`**, **`pqNoDeadlock`**, **`pqTakerLiveness`**: for every `le`, no order law. Correct: the heap must not drop or copy elements whatever `le` answers. **FAITHFUL (statement)** for 12–15.

Wrong-function evidence: I opened `Proofs/Phase7/DequeueWitness.lean` and found every `_sat` and `_wrong` theorem in the registry notes (lines 56–208). Each `_wrong` is a `¬ …V v` theorem from a kernel run, except `dqTwin_wrong` (section 5).

## 3. `noLoss`, `noLossNoTakeN` and CE-0121 (flags 1, 2)

**Refutation.** `DequeueTakeN.lean`: `bounded(10)`, one fiber `tryOffer 1`, `tryOffer 2`, `tryTakeN(Some 2)`, plan `[(0, 0)]`, schedule `takeNCs` (two preemptions), fuel 3000, `noLoss_breaks … (by decide +kernel)`. The theorem types are `¬ dqNoLoss` and `¬ pqNoLoss` (`fun H => … (H le)`). Registry `prop`/`thm`/`bug` match. No hypothesis assumes the bug away. SETTLED yes.

**Cause.** I read `D:359-377` and `QS:61-77`: `tryTake flatMap { case Some(a) => loop(i + 1, limit, a :: acc) … }`, no mask. A cancel inside `poll` between two steps drops `acc`. Correct.

**Decision 39 (fixed twin).** There is no Lean fixed twin. The control is the real `BoundedAsyncQueue#tryTakeN` (`Queue.scala:700-705`, one `F.delay`): 0/20 lost. That is a different implementation, not the `possible_fix`. By reading, the fix (`uncancelable` loop) meets `noLoss` on the refuting input: the loop cannot be canceled, it never blocks, and `.map(record)` runs inside the outer mask. Precedent: CE-0003 (review batch 3) passed with a fixed twin by reading only. So not a blocker, but C2 asks for the Lean twin.

**Flag 1: `noLossNoTakeN`.** The `AGENTS.md` rule ("if only an exotic input refutes a property, also state … for ordinary inputs") does not require it: `tryTake*N` with a cancel is an ordinary input. The restriction is still justified as a companion: it keeps the no-loss claim (issue #2920 rule) for every other method, and it does not replace the refuted statement. `tryOffer*N` stays in scope: a canceled batch offer leaves elements in the queue without an `offeredN` record, so it can only make `offeredOf` smaller; the drain removes them. Honesty: the registry note of `noLoss` names `noLossNoTakeN`, the note of `noLossNoTakeN` names the refuted entry and CE-0121, the wiki table lists 3/3b and 10/10b next to each other, and `bugs/CE-0121.yaml` `ordinary_inputs` says the same. **Justified and stated honestly.**

**Flag 2: CE-0121 record.**

| Field | Assessment |
|---|---|
| reproducer, `output` | Good. 20/20 trials lose elements for `Dequeue` and `PQueue`, bounded and unbounded; `Queue.bounded` control 0/20; `Queue.unbounded` also 20/20. v3.7.1 and `series/3.x` (`de84c01`). |
| `duplicates` | Good. Queries recorded with dates. I checked #2920 (closed 2022-06-17): the quote is correct. #2920 states the rule for `take`, not for `tryTakeN`; the record says so. |
| `Queue.unbounded` | Correct and important (it is the most used queue). Recorded as an open item; track Q's model has no `tryTakeN`, so `std.Queue.*.noLoss` does not cover it. The inventory rows `std.QueueSource.tryTakeN` and `std.Queue.BaseBoundedAsyncQueue.tryTakeN` are `todo` (correct, no entry claims them). C6. |
| `maybe_intended: Unlikely` | Too strong. Three facts point the other way and are not in the field: (1) `tryTakeN(maxN)(implicit F: Monad[F])` has only `Monad`, so the default cannot mask without an API change; (2) the Scaladoc (`QS:42-45`) says it is "simply recursively calling `tryTake`", and a caller who loops `tryTake` inside one `poll` loses elements in the same way; (3) `tryTakeN` never blocks, so a careful caller can mask the whole call (`uncancelable(_ => q.tryTakeN(n).flatMap(record))`, no `poll`) and loses nothing. Maintainers can call it "convenience, best effort". Write "possible". C2. |
| `likelihood: Medium` | The loss happens only to callers that put `tryTakeN` inside a `poll`. A caller with no mask loses a batch on a cancel right after the call returns, with an atomic `tryTakeN` too. So the extra loss is narrow. The reproducer uses 60,000 elements to make the window wide. I recommend priority **low**, unless the record shows a common library caller (for example an fs2 queue source) that runs `tryTakeN` inside `poll`. C2. |
| `possible_fix` | Correct; it already names the `Monad` constraint. |

Verdict entries 3 and 11: **FAITHFUL** (the refutation is sound; the record needs C2).

## 4. `tryOfferFrontN.atFront` and CE-0120 (flag 3)

- Statement `DqAtFrontV 0`: with room for all, the run ends `Succeeded`, `tryOfferFrontN` returned `[]`, the drain gives a permutation of `l`, then `xs`. The permutation leaves the front order free (both readings of a fix pass). Good.
- Scaladoc reading. `D:468-480`: "Attempts to enqueue the given elements at the front of the queue … This is a convenience method that recursively runs `tryOffer` … @param list the elements to be put at the front of the queue". "Recursively runs `tryOffer`" is a copy of the `QueueSink` text and matches the code literally. But the first sentence and `@param` are clear, and "first element at the front, the others at the back" has no use. The reading is correct.
- Refutation: `DequeueFrontN.dqAtFront_refuted` from the kernel run `frontNRun` (unbounded, `xs = [1]`, `l = [2, 3]`, drain `2, 1, 3`). Fixed twin 50 (`_tryOfferN(t)(_tryOffer)`): `fixed_frontN_0..4` meet the check on 5 inputs and 7 schedules; `old_frontN_fails`. Decision 39 met.
- Record: priority low (no race, convenience method), `maybe_intended: Unlikely`, duplicate queries recorded. Correct.

Verdict: **FAITHFUL.**

## 5. `queueTwin` (entry 9)

- Statement: `Dequeue.bounded(cap)` vs `Queue.boundedForConcurrent(cap)` (`cap ≥ 1`), `unbounded` vs `unboundedForConcurrent`; one fiber, the `Queue` methods; same halts both directions. Source (a) (twins).
- Weakness 1: the statement is not parameterised by a variant, so no `¬` theorem for a wrong function exists. `dqTwin_wrong` is `sameTW (vcode 5 2) … = false`: one default-schedule run of each side differs. That is not a refutation of a twin statement (it needs all schedules and fuel of the other side). This is the same gap as `implTwin` in review batch 19 (C2), which track M closed with a closed-state certificate.
- By reading, the one-sided wrong function (`takeFront` drops) breaks the statement: with one fiber, every schedule gives the same answers.
- Weakness 2: the one known code difference (`_take` releases an offerer without the `size - 1 < capacity` check) needs concurrent offerers; with one fiber it cannot show. The statement is true and weak.
- Companion: `dqSeqSpec` (battery) rejects two-sided wrong functions. The registry note does not name it.

Verdict: **FAITHFUL (statement, low strength)**, condition C3.

## 6. Track M mirror (`Std/MapRef.lean`)

- Four kinds (CHM `MR:161-270`, TrieMap `MR:327-436`, single map + `Ref.lens` `MR:138-159`, sharded `MR:72-131`), nine factories, 17 operations, `withDefaultValue` (`MR:449-520`), `MapRefOptionOps` (`MR:522-549`). Citations checked for `LensRef.access` (`K/Ref:454-458`) and the CHM setter (`putIfAbsent`, `remove(k, v)`, `replace(k, old, new)`).
- Difftest: 144,000 of 144,000 agree (each op ≥ 54,346), 109 of 109 fixed cases, now in both CI case lists (`ci.yml:79`, `:119`).

**Flag 5 (reference equality, ≤ 4 keys).** The mirror gives every new immutable `Map` a fresh id; Scala `Map1..Map4.updated` always builds a new object, `removed` of an absent key returns `this` (the mirror models both). From 5 keys, `HashMap.updated` returns `this` when the new value is `eq` the old one; the mirror does not model that. Effect on the statements: the identity matters only for the `access` setter (`SyncRef.compareAndSet`) after a write in its window. In the `seqSpec` domain the inner `set` writes a value different from the snapshot (`Props/Phase7/MapRef.lean:35-37`), so Scala builds a new object too. A `None` write is `removed` in both. The behaviour table makes new `Some` objects. `noLostUpdate` has no `access`, and `SyncRef.modify` compares with the map it just read. So the limit does **not** narrow any statement or change a result. The refutation uses 2 keys (exact). Note N1: say this in the `seqSpec` registry note.

**Flag 6 (MapRef big difftest binary).** I read the diff of `d6b4389` on `Std/MapRef.lean`. For `vv ≠ 150`, `srModIO`/`srUpdIO` give the old term `.delay (ML.srMod c g vv).fn` / `.delay (ML.srUpd c g vv).fn`; the `srMod`/`srUpd` bodies for `vv ≠ 150` are unchanged; only the `srWrite` codec changed, and only variant 150 reaches it. So the v3.7.1 path is the same. **No impact.**

MIRROR: yes for entries 16–18.

## 7. Track M statements (`Props/Phase7/MapRef.lean`)

16. **`mrSeqSpec`**: one fiber, all 17 ops plain and through `withDefaultValue`, any factory (shard count ≥ 1), any initial map and keys; one specification for all factories (twins). Hypothesis: no `access` with an inner `set` of another key (that case is entry 17). Witnesses `seq_sat_0..8` (33 ops, 40 answers, each factory). Battery 86, including one-sided variants. **FAITHFUL (statement).**
17. **`mrAccessKeyIndep`**: see section 8.
18. **`mrNoLostUpdate`**: `a0 + okJoined ≤ fin ≤ a0 + okOps`, all schedules with preemption, cancels, raises. Promise `K/Ref:92-96` (`update` retries). Wrong function variant 150 (read and write in two steps): `nlu_split_chm`, `nlu_split_single` (`¬ mrNoLostUpdateV 150`). "Never write" breaks the lower bound; "write twice" breaks the upper bound. **FAITHFUL (statement).**

## 8. `access.keyIndependent` and CE-0130 (flag 4)

- Refutation: `MapRefAccess.single_breaks` (`seqBad 0 5 1 [] cross 200`, kernel) gives `mrAccessKeyIndep_refuted : ¬ mrAccessKeyIndep`. `chm_meets` and `sharded2_meets` show that real twins of the same API meet the claim (the decision 39 role; the `possible_fix` (2) is not mirrored, which is acceptable because existing implementations already meet it). SETTLED yes.
- Is "key independence" promised? Two texts support it: `K/Ref:67-77` (the setter fails "because the contents changed since taking the snapshot"; the contents of key `k` did not change) and `MR:27` ("a total map from K to Ref"; the records cite `:28`, N6). The twins disagree on the same sequential program (source (a)). One text weakens it: `MR:29` ("conceptually similar to a `Ref[F, Map[K, V]]`").
- History (checked with read-only `gh` and `git`): PR #2901 (merged 2022-06-16) discussed this exact rule for `LensRef` (from PR #827: "writes to A that don't touch B don't break access's setter"); djspiewak: "it's probably more reliable to just invalidate the B writes unconditionally". Commit `5d95d65ffa` ("Relax LensRef constraints", 2022-04-18) removed the per-key check (`lensGet(a) eq snapshotB`) and made `LensRef.access` delegate to the underlying `access`. PR #4116 (2024-08-20) relaxed `access` in the `MapRef` implementations.
- Judgement: the behaviour is deliberate. `AGENTS.md`: "Known deliberate behavior is not a bug." The Lean refutation stays valid: it refutes the statement that the current Scaladoc makes. What is defective is the documentation, and the twins disagree. So CE-0130 must be recorded as **deliberate behaviour with a documentation gap**, not as a library bug: kind `doc` (or `doc-mismatch`), a title that says so, and an entry in `wiki/cats-effect/semantics.md` (contested or deliberate points). The record already says "Likely intended (high)" and names #2901, `5d95d65ffa`, #4116, and it proposes the doc fix first. Priority low is correct. C4.

Verdict entry 17: **FAITHFUL** (refutation of a documented statement), with C4 for the classification.

## 9. C2–C5 of review batch 19 (track M part 1, commit `032b9a9` and the files it changed)

| Condition | Asked | Found | Closed |
|---|---|---|---|
| C2 | name companions; one-sided variant; kernel refutation of `acTwinV` | Registry note and `AtomicCellWitness.lean` table name `acSeqSpec`, `acNoLostUpdate`, `acExclusive`. `Std/AtomicCell.lean`: `oneSided = 200`; `opIO` maps `v0 ≥ 200` to `v0 - 200` for `k = 1` and to `0` for `k = 0`; `v0 < 200` unchanged, so `v = 0` and variant 100 are unchanged. `AtomicCellTwin.twin_oneSided : ¬ acTwinV twinV`: `side0` (kernel, `AsyncImpl` halts `Succeeded(5)`), `cert_exact` (closed state set, `CertP.certExact`), `cert_obs` (no observation `Succeeded(5)`, and one `Succeeded(())`, so not vacuous), `outcomesP_iff_of_cert`. Module in `heavyModules`. | yes |
| C3 | fix `ordinary_inputs`; commit the 0/40 control | `bugs/CE-0100.yaml:120`: "The mirror can express it … The registered harness cannot: it joins every fiber before the use body ends". `reproducers/CE-0100/ControlD.scala` exists; result 39/40 vs 0/40 recorded. | yes |
| C4 | golden case for scenario D | `track_h_hotswap.jsonl` and `.expected.jsonl`: 19 `hsD` cases each; both CI case lists include the file. | yes |
| C5 | wiki priority; `swapOrder` note | `hotswap-model.md:62-64`: priority medium with the reason. `RegistryHeavy.lean` `swapOrder` note: one reason per hypothesis, companion `seqSpec`, and "the pure-acquire hypothesis narrows the statement". | yes |
| N1 | `ci.yml:79` redirection | `> /dev/null` is now at the end. | yes |

## 10. Inventory

- Track D: rows link to the entries; `std.DequeueSink.tryOfferFrontN` is `modelled` (refuted entry). Private helpers (`_tryTakeN`, `_tryOfferN`, `QueueSink.tryOfferN#2`, `QueueSource.tryTakeN#2`) are excluded with `internal:`; their public callers are modelled through the entries. The reason applies.
- Track M: 73 rows linked (54 `std.MapRef*`, 19 `kernel.*`), 7 new exclusions. Five `internal:` (`fnone0`, `fnone`, `delay` of the private impl classes): the reason applies. Two `deferred:` (`std.MapRef.mapRefInvariant`, `MapRefInvariant.imap`, "no statement of track M uses it"): the reason does not apply. `deferred:` is for Phase 9 runtime rows and monad-transformer instances (`wiki/methodology/inventory.md:29-31`). `imap` has behaviour (`fa(k).imap(f)(g)`, `MR:441-446`), and the same kind of row in track D (`std.Dequeue.catsInvariantForDequeue`) is `todo`. C5.
- N2 (consistency, not a rule break): rows of the refuted entries CE-0121 (for example `std.DequeueSource.tryTakeFrontN`, `std.PQueueSource.tryTakeN`) and CE-0130 (`kernel.SyncRef.access`) stay `todo`; rows of refuted CE-0100 became `modelled` in batch 7.3. The audit rule allows both (`modelled` needs a proven or refuted entry; `todo` may link to any entry).

## 11. Other flags

- **Flag 6, `DequeueWitness` `maxHeartbeats 0`**: not a forbidden option (`AGENTS.md` list); other heavy modules use it (`AtomicCellTwin`). It runs in `HeavyProofs` only. Risk: CI time, not soundness. **No impact.**
- **Flag 6, pqueue name base 130000 → 140000**: `fresh` does not use the RNG, so only case names change; the 180,000 counts were made before the merge with the same programs. **No impact.** The merged generator has new templates (`tpl_mr`), so the same seed now gives other cases; the counts stay valid for the recorded commit `31e3366`.
- **Flag 7, `selftest.py` time** (60 s limit, 42–70 s under load): note only. CI shows the real margin; do not raise the limit without the user (it is a CI gate).

## Blockers

None.

## Conditions

- **C1** (gate): CI green on `039be08` (run `49255562424`), including the `heavy-proofs` jobs for `DequeueBattery{A,B,C}`, `DequeueWitness`, `MapRefBattery{A,B}`, `MapRefWitness` and `AtomicCellTwin`. At review time the run was `pending` (read-only `gh run view`). The orchestrator must confirm it before batch 7.5 or Phase 8 starts.
- **C2** (CE-0121): (a) `maybe_intended` → "possible", with the three facts of section 3 (`Monad`-only signature, Scaladoc "simply recursively calling `tryTake`", a non-blocking call can be masked whole); (b) rewrite `likelihood` (only callers that run `tryTakeN` inside `poll` lose more than with an atomic version) and set priority low, or give evidence of a common caller with that shape; (c) decision 39: add a Lean fixed twin (variant: the loop in `uncancelable`) and a `TwinChecks` module that checks `noLoss` on the refuting input with `takeNCs` and some preemption schedules, as `DequeueFrontNFixed.lean` does.
- **C3** (`queueTwin`): make the statement take a variant (`DqQueueTwinV v`, `dqQueueTwin = DqQueueTwinV 0`); give a kernel refutation `¬ DqQueueTwinV (one-sided v)` (one-fiber schedule independence, or a closed-state certificate as `AtomicCellTwin`); name the companion `dqSeqSpec` in the registry note. Optional: a two-fiber form that can see the `_take` release difference.
- **C4** (CE-0130): record it as deliberate behaviour with a documentation gap: `kind` `doc`, a title that says the Scaladoc does not describe the deliberate `LensRef`/single-map `access` rule, and a line in `wiki/cats-effect/semantics.md` (deliberate points) with PR #2901, commit `5d95d65ffa` and PR #4116. Do not count CE-0130 as a library bug in summaries.
- **C5** (inventory): `std.MapRef.mapRefInvariant` and `std.MapRef.MapRefInvariant.imap`: status `todo` (no exclusion), as `std.Dequeue.catsInvariantForDequeue`.
- **C6** (open item): CE-0121 on `Queue.unbounded` (and `Queue.bounded` outside 2..65533): add `tryTakeN` to the track Q model and a `noLoss` statement that includes it (expected: refuted by CE-0121), or record in the track Q registry notes that `std.Queue.*.noLoss` excludes `tryTakeN`. Before the Phase 7 gate.

## Notes

- N1 (low): `std.MapRef.seqSpec` registry note: add one sentence on the 4-key limit of the identity model and why it does not change the statements (section 6).
- N2 (low): inventory status of rows of refuted entries (section 10).
- N3 (low): `pqSeqSpec` could drop antisymmetry by allowing any least element at each `take` (a set of traces). Not needed for the gate.
- N4 (low): `dqTakerLiveness`: "factory hangs" meets it through `QuietBlock`; the chosen wrong function is correct. Name `dqNoDeadlock` as the companion that rejects "factory hangs".
- N6 (low): `MR:28` in `bugs/CE-0130.yaml`, the registry notes and `Props/Phase7/MapRef.lean` should be `MR:27` ("This is a total map …"; line 28 is the empty doc line). Fix with C4.
- N5: confidence 0.85. Mirrors are spot checks plus the difftest counts; open statements are true by reading only; kernel facts come from reading the theorem files, not from a build.
