# Phase 8 track Q6 notes (2026-12-15): `std.Queue.Concurrent.seqSpec` proven

Source: own work (implementation agent, batch 8.11, decision 93).

## Result

`CatsEffectInLean.Proofs.Phase8.QueueConcSpec.concSeqSpec_proven : Props.Phase7.Queue.concSeqSpec`.
Axioms: `propext`, `Classical.choice`, `Quot.sound`. All `ConcAny` kinds (`boundedConc cap` with
`1 ≤ cap`, `unboundedConc`, `synchronous`, `droppingConc cap` and `circular cap` with `1 ≤ cap`),
all scripts, all `PChoice` schedules and fuel. No hypothesis beyond `ConcAny`.

## Modules (all heavy, import Lean through the fsym tactics)

| Module | Lines | Content |
|---|---|---|
| `QueueFam3` | 286 | root start as `FA0` chains (`TrA0`, 5 kinds); done-during-join and drain as `FD` chains (`TrD`, `DFr`); `MStep` facts of the end-of-script and join steps |
| `QueueConcCore` | 1196 | generic coupling: `ChildI` (child interface), invariants `Run`/`Idle`, the 8 `MultiFiber.Spec` obligations, `outcomes_of_child` |
| `QueueConcChild` | 295 | `mkChildI`: a `ChildI` from a dispatcher `Disp` (each op: `NBD` non-blocking chain + `specOp` step, or `BlkD` blocking chain A/B/C ending in a suspended state) |
| `QueueConcSpec` | 305 | dispatchers `dispA` (abstract kinds, free cap) and `dispS` (Synchronous), `childA`, `childS`, the theorem |

## Design points

- The child is a family over the child frame `CFr` at each position. Positions are classified by
  a segment inductive `CSeg` with a rank; the classification uses strong induction on the rank
  (`Nat.strongRecOn`) and `onF_next`, because `cases` on a concrete `FChain` fails.
- The blocked end states of `take`/`offer` (`takeD`, `offerD`, `sOfferD`, `sTakeD`) are not
  transparent (`TrC`): the step writes the child's own cont cell (`conts.set c waiting`). So the
  core has a separate case: `CNorm` disjunct `BlkX` (one `MStep` to a suspended state with the
  listed field equalities, `RootKeep`, events = spec, spec flag = true) and the `Run` case `cblk`.
- `ChildI` hides the queue kind: state value `sv q`, invariant `Ok q` (`True` for the abstract
  queue with `sv q = stQ q q.length`; `q = []` for Synchronous with `sv _ = sv0`), the drain steps.
- The root reads the child only at `j0`, `jp4`, `jp7` (track Q5), so the root families use the
  Q5 cuts `jp3_jp4_F`, `jp4_jp5_F`, `jp5_jp7_F`, `jp7_jp8_F`. `QueueFam.jpB_F`, `jpC_F` are marked
  superseded (review 30, N4).

## Real library

`spikes/queue-conc-seq/QueueConcSeqCheck.scala`: 9 kinds × 1555 scripts (length ≤ 4 over offer,
tryOffer, take, tryTake, size, cede). FIFO 13995/13995, TestControl (2 seeds) 27990/27990,
default runtime 13995/13995, `CHECK OK concSeqSpec`, on v3.7.1 and on `3.7.1-89-de84c01`.

## Lean findings

- A section `variable (hq : …)` is not included in a `theorem` whose statement does not mention
  it, even if the proof uses it: add `include hq in` (a `def` includes it from the body).
- `cases` on an `Option`/`Nonempty` disjunction: `rcases h with ⟨d⟩ | ⟨d⟩` does not destruct
  `Nonempty`; use `rcases h with h | h` then `obtain ⟨d⟩ := h`.
- `simp [specOp, ruleK, hn]` with `hn : ¬ q.length < cap` after `q = a :: q'` leaves
  `cap ≤ q'.length + 1`; derive that fact first (`simp at hn; omega`) and pass it to `simp`.
- An implicit-first structure (`RB {o} g …`) misparses as `RB o g`; write `RB (o := o) g`.
- Pattern-metavariable `rw` with eta lemmas (`{ H with ready := H.ready } = H`) needs explicit
  arguments.
- A multi-line structure instance as an argument after `resume … {` gave a parse error; a helper
  `def` (`cedeEntry`) and `change` fix it.
- Lean 4.35 names: `List.pairwise_singleton`, `List.Nodup.getElem_inj`, `Nat.strongRecOn`.

## Remaining (other rows)

`std.Queue.Async.seqSpec` needs its own decoder equations (`QueueAsync.Obj.ofId?`), op chains
(ring buffer) and a `ChildI`; the core is reusable. `std.Queue.twinSeq` needs the Async side,
a progress lemma and the unbounded-pair argument.
