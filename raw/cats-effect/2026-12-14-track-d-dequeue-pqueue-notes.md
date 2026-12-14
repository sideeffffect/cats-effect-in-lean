# Track D notes: Dequeue and PQueue (Phase 7, batch 7.4), 2026-12-14

Own findings. Source: Cats Effect v3.7.1 (`eb0cc258`), `std/shared/src/main/scala/cats/effect/std/`
`Dequeue.scala`, `PQueue.scala`, `QueueSink.scala`, `QueueSource.scala`, `internal/BankersQueue.scala`,
`internal/BinomialHeap.scala`.

## Source facts

- `Dequeue.bounded(cap)` allows `cap = 0` (`assertNonNegative`, D:271-272); `unbounded` = `bounded(Int.MaxValue)` (D:84-85). Same for `PQueue` (P:57-68, P:210).
- `BoundedDequeue._take` (D:199-240): the second case always releases one offerer. `Queue`'s `AbstractQueue` checks `size - 1 < capacity` first (Queue.scala:437-446). So `Dequeue` and `Queue.boundedForConcurrent` differ in code. With one fiber the results are the same (twin statement 8).
- `PQueueImpl.take` (P:119-156): `await = (poll(taker.get) *> poll(take)).onCancel(cleanup.flatten)`; no `notifyNextTaker` (Dequeue and Queue have one). No size water guard either.
- `PQueue.tryTakeN` Scaladoc (P:230-231): the order of elements with equal priority is undefined. PR #2298 (2021, "PQueue respects FIFO for elements at the same priority") is older than the binomial heap code; the current Scaladoc says "undefined".
- `BankersQueue` and `BinomialHeap`: read, no defect found.

## CE-0120

`DequeueSink._tryOfferN` (D:492-500) recurses with `tryOfferN(t)` (D:497) = `QueueSink#tryOfferN` (QueueSink.scala:57-58) = `QueueSink.tryOfferN(t, tryOffer)` (:63-72), and `tryOffer` = `tryOfferBack` (D:490). So `tryOfferFrontN(list)` puts only the head at the front. Real output (scala-cli, v3.7.1 and 3.7.1-89-de84c01): after `offerBack(0)`, `tryOfferFrontN(List(1, 2, 3))` returns `Nil`, drain `List(1, 0, 2, 3)`. Lean: `dqAtFront_refuted` (kernel run: drain 2, 1, 3 for xs = [1], l = [2, 3]); fixed twin = variant 50 (recursion `_tryOfferN(t)(_tryOffer)`), checked on 5 inputs × 7 schedules. Duplicate searches: none upstream (see `bugs/CE-0120.yaml`).

## Model

- Namespaces: 120 (Dequeue: closures tags 0-31, object `cloVal 120 100 [cap, state ref, variant]`, descriptors tags 120-129), 122 (PQueue, same layout), 124 (harness). 121, 123, 125-129 are free.
- Binomial heap as `Val` trees `pair (nat rank) (pair value (listV children))`; merge by structural recursion on two lists (no `partial def`).
- Variant code `vcode i w = 4 i + w + 1` (w: raises, hangs, drops, doubles); Dequeue ops `DOp.idx` 0-13, factories 14 (bounded), 15 (unbounded); PQueue ops 0-6, factories 7, 8. `vFixed = 50`.
- Lean name clash: inside `namespace CatsEffectInLean.Props.Phase7.Dequeue`, `Dequeue.newIO` resolves to the harness's own `newIO`, not to `Std.Dequeue.newIO`. Use full names.

## Difftest

- Ops: `dqNew {cap, unb}`, 14 `dq*` ops (`q`, and `v` or `n`), `pqNew`, 7 `pq*` ops. List arguments are literal pair chains; results of `tryOffer*N`/`tryTake*N` are list values (typecheck type `('list', A)`). `PQueue` order in the runner: `VNat` by value, other values a `TypeError` (generator offers numbers only); Lean `PQueue.natLe`.
- Scala gotchas: (1) `Json` object `val V2Ops = ... ++ DqOps` before `val DqOps` gave a `NullPointerException` in the static initializer: make `DqOps` a `lazy val`. (2) `optVal` (Option to Left/Right) already existed (track H). (3) Keep the op call synchronous (`dqOf(atom(q, env))`, not `IO(dqOf(...)).flatMap`): an extra `IO` step would add a run-loop step that the Lean translation does not have.
- `tpl_dq`/`tpl_pq` (`tpl_dp`): parent uses only non-blocking ops, fibers with blocking ops are canceled, others joined: no `blocked` outcome added (self-test budget). Defaults `p_dq = p_pq = 0.03`; runs use `--boost tpl_dq=34 tpl_pq=34 --max-size 10` (about 0.09 s per case; the least frequent op `dqTakeBack` in 31 % of cases).
- First runs: 30/30 fixed cases, 300 + 300 generated cases agreed at once.

## Kernel cost

One `decide +kernel` run of a one-fiber script of 15 ops (fuel 3000): about 17 s and 3 GB. Battery: 58 Dequeue rows + 30 PQueue rows (size drops/doubles meaningless); the `#eval` scan showed every other variant breaks the seqSpec scripts.
