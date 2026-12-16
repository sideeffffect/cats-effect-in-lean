# Phase 8 batch 8.13, track Q8: `std.Queue.twinSeq` (notes)

Date: 2026-12-16. Branch `feat/queue-twinseq-q8` (base 7715b99).

## Result

- `std.Queue.twinSeq` is **false in the model** and stays `open` (not refuted).
- `QueueTwinSeq.twinSeq_false_model : ¬ twinSeq`. Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- Input: cap 2, pair (`unboundedConc`, `unbounded`), script `List.replicate (intMax + 1) (.offer .unit)`.
  The Concurrent side (`block intMax`) has a halting run that is `blocked`. Every Async run is `done`.
- The same difference is in the Scala code: `unboundedForConcurrent` = `boundedForConcurrent(Int.MaxValue)`
  (`Queue.scala:101-103`), `unbounded` with `Async` = `UnboundedAsyncQueue` (`:105-106`).
- No bug record: a reproducer needs about 2^31 queue cells (about 48 GB; 20 GB memory rule; review 25 N2).
  So the row cannot be refuted under the project rules, and it cannot be proven.

## Progress lemma (new, reusable)

- `QueueTwinSeq.concProgress` (all `ConcAny` kinds) and `asyncProgress` (all `AsyncAny` kinds): for every
  script, the harness `runs k [s] [] (.join [0])` has a run that halts, and it meets `QQ` (events and
  summary of `specRun`). This closes the progress gap of review batch 24 N3.
- Generic: `MultiFiberProg.exists_obs_of_prog`. A `Prog` gives ranked run and idle predicates over a
  `MultiFiber.Spec`. Rank = `Nat × Nat × Nat` (lexicographic); potential = (rank, run bit). Each step
  decreases the rank or keeps it and continues; an auto-yield may keep the rank only when
  `autoCedeIters ≤ cancelationCheckThreshold` (counters after a resume are 512 / 1024). The proof is
  well-founded induction on `Prod.lex`; it builds one `PChoice` list (always resume a chosen ready task).
- Queue instance: `QueueProg.exists_run_of_child` (any `ChildI` with a dispatcher). Schedule: the root
  runs its start chain and the join protocol to the suspended `contGet`; then the child runs alone to
  its end (or blocks); the woken root joins and drains. Ranks: start (4,d,0), join (3,k,0), child
  (2,n,d) with the Q6 position rank, ceded idle (2,m,1), blocked / done child (1,0,_), root after the
  join (0,n,d). `QueueProgPos.lean`: ranked copies of the Q6 child-position lemmas (`CPR`, `cnormR`,
  `cseg_endR`, `PPosR`, `pnormR`).

## Real library

`spikes/queue-twin-seq`: 3 pairs, caps 2, 3, 4, 65533; all 1555 scripts of length ≤ 4. FIFO 13995/13995,
TestControl (3 seeds, result sets) 13995/13995, default runtime 13995/13995 on v3.7.1 and on series/3.x
`3.7.1-89-de84c01`. Classes: BoundedQueue vs BoundedAsyncQueue, DroppingQueue vs DroppingAsyncQueue,
BoundedQueue vs UnboundedAsyncQueue.

## Still missing

- A variant for ordinary scripts (fewer than `intMax` ops) needs `o'.out = o.out`. `SeqSpec` and `QQ`
  fix only `events o.out`. Missing lemma: every value in `o.out` of the harness is an `ev t i x` value
  (then `out` is the reverse encoding of `events out`). No generic out-invariant exists in the project;
  the cheapest route is to carry `H.out = enc es` instead of `events H.out = es` in the Q6 core
  invariants (`Run`, `Idle`, `RB`, `RC`, `NBD.ev`, `BlkD.dOut`). Not done (about 40 lemmas).
- Decision: no new registry row for the variant now; stating it without the out lemma adds an open
  row with no new evidence.

## Lean findings

- `rcases` does not unfold a definition (`SChg`, `RootStep`) unless it is the last pattern: use nested
  anonymous-constructor patterns.
- `omega` does not see through `({} : Config).cancelationCheckThreshold`: write `show a ≤ 512` first.
- No Mathlib: no `convert`. Rewrite the hypothesis and `exact` instead.
- Lexicographic rank: define `RkLt` with explicit components and prove the cases with `omega`; `simp`
  on `Prod.Lex` made no progress.
- A goal `(rootEnd H …).fst.heap.broken = none` needs `show H.broken = none` before `rw`.
- Spec lemma over `List.replicate (intMax + 1) …` by induction on `n` with `q.length ≤ c`: never
  evaluates `intMax`.
