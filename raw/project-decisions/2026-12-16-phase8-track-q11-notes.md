# Phase 8 batch 8.16, track Q11: the one-child coupling core generic in the harness

Date: 2026-12-16. Branch `feat/generic-core-q11`. Base: `97778e2`.

Goal (first track of a multi-track job, review 35 N5, decision 104): make the coupling core of
tracks Q6–Q10 generic in the harness, so that the Dequeue harness (`DH`) can use it for
`std.Dequeue.queueTwin` and `std.Dequeue.seqSpec`.

## Result

1. The core is generic. The Queue proofs go through it. No registered theorem changed its type.
2. The Dequeue harness instance `dHI` is complete (all 17 fields). The root starts of the four
   targets of `queueTwin` exist.
3. The child side of the Dequeue harness is not started (plan below).

No row changed status. No bug record. No new axiom (`#print axioms dHI`, `qHI`: `propext`,
`Classical.choice`, `Quot.sound`).

## What is generic now

- `Proofs/Phase8/OneChildHarness.lean` (heavy, new):
  - `HN`: the five closure terms of a one-child harness: `jNext`, `jRec`, `cNext` (the
    `joinNext`, `joinRec`, `cancelNext` continuations), `drIO` (the drain), `sIO` (script 0).
  - The root and child families as functions of `N : HN`: `j0`, `j0R`, `jp1`..`jp8`, `rootUnc`,
    `rootWaitG`, `rootWokenG`, `jn`, `cn`, `dr`, `j0D`, `jnD`, `cnD`, `drL`, `childNew`, `cBL`,
    `jStartL`. With the Queue terms they are the old families by `rfl` (`QueueHI.*_eq`).
  - `Harness`: `N`, `env`, and 17 step facts of the fixed harness code (8 root join `MStep`s,
    5 `FChain`s after the child is done, 3 child-end `MStep`s, the woken-root resume equation).
  - Generic lemmas for any environment: `childNew_resume`, `init_resume`.
- `QueueConcCore.lean`: every definition and lemma takes `HI : Harness`. The final spec is a
  value `Sp : List (Nat × Nat × Val) × Bool`; the child interface is `ChildI HI o Sp ss`; the
  end bookkeeping is `BKe Sp out q` (`QueueSpecSteps`, `bk_nil_iff`: `BK r s₀ out q []` is
  `BKe (specRun r [] s₀) out q` by `Iff.rfl`). `outcomes_of_child` gives `QQ Sp ob`.
  Only `qq_seq` stays Queue-specific (it reads `Props.Phase7.Queue.events`).
  `trD_resume`, `step_end_none`, `step_end_some`, `ne_end_of_mstep` take the environment as an
  argument; `rS`, `rS_trR`, `rstep_live`, `rstep_done` take `HI`.
- `QueueHI.lean` (heavy, new): `qN`, `qHI` (fields = the existing `QueueFam3`, `QueueFamL`,
  `QueueFam2` lemmas; the types match by definitional unfolding).
- `QueueConcChild`, `QueueProgPos`, `QueueProg`, `QueueConcSpec`, `QueueAsyncSpec`,
  `QueueTwinSeq`, `QueueTwinSeqOrdinary`: instantiated with `qHI` and
  `Sp = specRun r [] s`. Intermediate lemmas (`concQQ`, `asyncQQ`, `same_of_qq`, ...) now say
  `QQ (specRun r [] s)` in place of `QQ r s`; none of them is registered.
- `QueueProg` keeps `envOfG qG` in its own statements; the core's `qHI.env` is the same term
  by definition. `rw` needs the syntactic form, so `cmm (envOfG qG)` is used where a rewrite
  follows, and `cmm qHI.env` where the hypothesis comes from the core.

## Evidence: the theorem types did not change

- `git diff 97778e2 -- <file> | grep -c '_proven\|_false_model'` gives 0 for `QueueConcSpec`,
  `QueueAsyncSpec`, `QueueTwinSeqOrdinary`, `QueueTwinSeqFinite`, `QueueTwinSeq`. The
  statement lines of `concSeqSpec_proven`, `asyncSeqSpec_proven`, `twinSeqOrdinary_proven`,
  `twinSeqFinite_proven`, `twinSeq_false_model` are not in the diff.
- `git diff 97778e2 -- CatsEffectInLean/Props CatsEffectInLean/Proofs/Phase7` is empty: the
  registered propositions and the Phase 7 queue theorems did not change.
- The heavy audit (`check_heavy_module.sh`) checks that each registered theorem has the type of
  its registered proposition.

## The Dequeue instance (`Proofs/Phase8/DequeueHI.lean`, heavy, new)

- Environment: `denv = henv natLe` (the environment of every Dequeue statement) as
  `envOfG dG`. `dhenv_callV_lib`: `denv.callV (2 * valToNat c + 1) = dhenvAt c`, proved from
  the real `ofId?` / `objOf?` functions of `Dequeue`, `PQueue`, `QueueConcurrent`,
  `QueueAsync`, `QueueFactory` and `DH` (no decoder copy).
- `dequeueProfile`; tactics `dfsym_step`, `dfsym_run n`, `dmsym_eq` (the Q4/Q5 tactics with
  this profile).
- `dN`: `DH.joinNext`, `DH.joinRec`, `DH.cancelNext`, `Dequeue.drainIO`, `scriptIO o 0`.
  The program shape of the root join, cancel and drain is the same as in the Queue harness
  (`Props/Phase7/Dequeue.lean:328-372` vs `Props/Phase7/Queue.lean:312-325`), only the closure
  tags differ (joinRec 5 vs 15, cancelNext 6 vs 5, drainK 7 vs 6).
- `dHI : Harness`, all 17 fields by symbolic runs (each a few seconds; the whole module about
  10 s).
- Root starts (`FA0`, frame `AFr`, 4 steps each): `d_root_init_dq cap s`, `d_root_init_dqU s`
  (variant 0), `d_root_init_qBounded cap hc s`, `d_root_init_qUnbounded s` (the twin queues
  in the Dequeue harness). Cell 0 holds `Dequeue.St.empty.toVal` or `stQ [] 0`.

Gotcha: `fsym_run` compares the reached state with the target syntactically (`==`). The
generic families mention the abbreviations `CM`, `cmm` and the `HN` projections; the run
produces `CounterMask` and reduced closures. `dsimp only [FD, CM, cmm]` (after `unfold ... dN`)
before `dfsym_run`, and `dsimp only [CM, cmm]` before `dmsym_eq`, fix it. `fsym_step` compares
with `isDefEq` and needs no `dsimp`.

## Plan for the next tracks (estimates)

Target rows: `std.Dequeue.queueTwin` (both directions, pairs `(dq cap, q (boundedConc cap))`
and `(dqU, q unboundedConc)`, `QueueOp` scripts) and `std.Dequeue.seqSpec` (`DqKind`, `SeqOp`
scripts, all DOps).

1. **Track Q12: generic child builder** (1 track). Make `QueueConcChild.mkChildI` generic in
   the op type, the spec step (`specOp`-like: events and new contents or block), the state value
   and `HI`; `Rule`/`Op`/`BK` become parameters. Same for `QueueProgPos`/`QueueProg` (progress:
   `exists_run_of_child`), which today fix `qHI`. Risk: low (the Queue instance shows the
   shape); most work is parameter plumbing like this track.
2. **Track Q13: the Queue ops in the Dequeue harness** (1 track). The twin's queue side runs in
   `denv` with `DH.opBody` / `DH.offerPoll` (the `offer` records `offerStart` first) and
   `opProg` (it tests `Dequeue.objOf?`, `PQueue.objOf?` before `QueueFactory.famOf`). Needs the
   decoder facts for a free queue object id in `denv` (`QueueDec.DecQ` plus `Dequeue.objOf? o =
   none`, `PQueue.objOf? o = none`), then the op chains for offer, tryOffer, take, tryTake,
   size (non-blocking and blocking A/B/C cuts) with `dfsym_run`. Then `QQ` for the queue side.
   Most chains are copies of `QueueFam`/`QueueFam2` with the `DH` closures.
3. **Track Q14: the Dequeue ops** (1–2 tracks). Decoder facts for a free dequeue object id
   (`Dequeue.objOf? o = some (cap, 0, 0)`, like `QueueDec.decQ_objId`), the `BankersQueue`
   state codec (`BQ`, `St.ofVal?`) and its list view, then the chains of the `QueueOp` subset
   (offerBack, tryOfferBack, takeFront, tryTakeFront, size) for `queueTwin`, and of all DOps
   (front/back variants, `reverse`, `tryOfferN`, `tryTakeN`) for `seqSpec`. The `tryOfferN` /
   `tryTakeN` loops need induction lemmas (like the drain loop). Risk: medium (the
   `BankersQueue` rebalancing must match a list; `SeqOp` limits `tryOfferFrontN` to at most one
   element because CE-0120 refutes the longer case).
4. **Track Q15: bridge and progress** (1 track). The `dqSpecRun` bridge (`dqSpecRun` has the
   same final shape as `specRun`: `(7, 0, ocSucceeded unit)` then the drained elements), the
   `events` reading of `Props.Phase7.Dequeue`, progress for both sides, and the two theorems:
   `dqQueueTwin` from the two `QQ` facts and two halting runs (as `twinSeqOrdinary_proven`);
   `dqSeqSpec` from `QQ` with the dequeue spec. Before proving, smoke-test both statements on
   the real library (`spikes/`, as tracks Q6–Q10).

Total: 4–5 tracks after this one. `queueTwin` first (tracks Q12, Q13, Q14 with the QueueOp
subset only, Q15); `seqSpec` then needs the rest of Q14.

## Checks

See the final report of the track (exit codes of all CI checks and the heavy modules).
