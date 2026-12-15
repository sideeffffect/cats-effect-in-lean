# Phase 8 batch 8.6, track Q: notes (2026-12-15)

Source: own work of the track Q agent. Lean modules `CatsEffectInLean/Proofs/Phase8/MChain.lean`,
`MSymRun.lean`, `JoinRoot.lean` (all heavy: `HeavyProofs`, `heavyModules`).

## Result

- Root side of the Queue harness start-then-join protocol proven for any frame (free root
  resume tag `rt`, free idle fiber entry `g`, free child entry `c`, free heap `h`):
  - `JoinRoot.j0_to_j8`: child has no outcome. 8 `MStep`s from `joinNext o [fiber 1] [0]` to
    `endFiber` with the root `suspended := true` in `contGet s`, `s = h.conts.length`. Effects:
    one new cont cell, set to `waiting`; `handles + 1`; the child gets callback
    `(h.handles, join s)`; root finalizers `monitorDeregister s`, `contGetFin s`,
    `joinClear 1 h.handles`.
  - `JoinRoot.rootWoken_resume`: `resume` of the root after the callback woke it
    (`asyncContinueSuccessfulR`, `.val a` on the object stack) pops the finalizers and masks,
    emits `joined` `(7, (0, a))` and continues at `joinNext o [fiber 1] []` (`r0 = jn`).
  - `JoinRoot.j0_done`: child already has outcome `oc`: `joined` at once (4 steps), no cell, no
    handle.
  - `JoinRoot.jn_to_cn`: empty join list, done child: `cancelAllIO` gives `cancelOf 1 (some _)
    = pure ()`, the root reaches `cancelNext o []` (the kind-specific drain starts there).
- Not done: the child side, the coupling invariant, the `MultiFiber.Spec` instance, the queue
  `seqSpec` rows, `twinSeq`. All stay open.

## Tools

- `MChain cfg mm env s t`: reflexive-transitive chain of `MStep` (`MultiFiber.MStep`, no
  `chkRun`). `MChain.trans`, `OnChain`.
- `msym_run n`: copy of the `sym_run` driver for the queue harness environment `henv`
  (`queueProfile`: `qG _ = henv.callV`, `qG_lib` from `SyncHandoffTactic.henv_callV_lib`). It
  builds `MStep` proofs (`isEndIO = false`, `canceled = false`, step for all counters). With an
  explicit target it stops at the first state equal (after normalization) to the target.
- `msym_eq`: proves `lhs = rhs` (or assigns a metavariable `rhs`) by the same normalizer. Used
  for `resume` (`rootWoken_resume`).

## Findings

- A multi-line structure instance literal inside `let c : Ctx := { ... }` in a `do` block, and a
  multi-line `{ x with a := .., \n b := .. }` in a theorem statement after `MChain ...` gave
  "unexpected identifier; expected '}'". Workaround: one line, or a separate `def`.
- Hypothesis rewrites in `unblock` match only the exact blocker. A projection `c.outcome` of a
  free fiber does not match; write the fiber as `{ c with outcome := some oc }` (any `c` with
  `c.outcome = some oc` equals it: `fiber_with_outcome`).
- `List.set` on `h.conts ++ [cell]` at `h.conts.length` stays in the normal form; `simp` closes
  it (`heapWait_conts`).
- `resume` with `asyncContinueSuccessfulR` runs `succeededK` through all continuations inside one
  call. So the wake path of the join is one `resume` equation, not an `MStep` chain.
- The child-done path ends after 4 steps in the drain: `tryTakeIO o` blocks on the free object
  id `o` (`Obj.ofId?` decodes it). A free capacity needs decoder copies with equality proofs.

## twinSeq unbounded pair (review batch 25, N2)

`ruleOf .unboundedConc = .block intMax` and `ruleOf .unbounded = .unbounded`. They differ only
at intMax = 2^31 - 1 queued elements. A Scala reproducer must hold about 2^31 list cells (about
48 GB of heap with compressed pointers off, at least 16 GB with the smallest encoding plus the
boxed `Integer`s). The project rule allows at most about 20 GB for one process. So no reproducer
and no bug record. It stays a candidate note on `std.Queue.twinSeq`.

## Memory

Each `lake build` of the three modules: under 2 GB, under 10 s.
