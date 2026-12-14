# Phase 8 batch 8.3, track P2: proof of `std.Mutex.lock.seqSpec` (2026-12-14)

Own notes of track P2 (agent notes, source for wiki/methodology/phase8-proofs.md and
wiki/lean/kernel-evaluation.md).

## Result

- `Proofs.Phase8.MutexSeq.mutexSeqSpec_proven : Props.Phase7.Semaphore.mutexSeqSpec`. The type is
  exactly the registered property. `#print axioms`: propext, Classical.choice, Quot.sound.
- Build of `Proofs/Phase8/MutexSeqSpec.lean`: 2:43 min, 2.0 GB (with `set_option Elab.async false`).
  Not heavy (decision 55 limit: about 5 min).
- Real library: `spikes/mutex-seq/MutexSeqCheck.scala`, all 511 scripts of length 0..8 over
  lock / lockNested. FIFO executor 511/511, TestControl 4 seeds 2044/2044, default runtime 511/511,
  `CHECK OK mutexSeqSpec`. Same on v3.7.1 and on series/3.x `3.7.1-89-de84c01` (`de84c01f76`).

## Proof structure

1. `Proofs/Phase8/SingleFiber.lean`, `outcomes_of_good` (generic over the mask model and the env):
   if from the initial family a chain of steps (`RunF`) reaches boundary families (`B`), and from
   each boundary family a nonempty chain (`RunF1`) reaches another boundary family or an end family
   (`Term`), then every observation of `outcomesP` satisfies `Q`. Invariant `Inv` over scheduler
   states: init / run / ready (after preempt or auto-yield) / term / halted. With one fiber a
   preemption only puts the fiber in the ready list; the next `pick` resumes it with resume tag
   `AutoCedeR`. So the families take the resume tag and the fiber-table entry as parameters
   (`Param`). axioms: propext, Quot.sound.
2. `Term` has no `Param`: an end state of a completed fiber has resume tag `DoneR` for every `rt`.
   `Param` was needed only in the ready case, where an end family is impossible (`chkRun` is false
   at `EndFiber`).
3. Families `bndF rest ds out`: fiber at `seqStepIO m rest`, mutex `Ref` = `None`, `Deferred`
   table `ds`, trace `out`. Segments: `initSeg` (2 steps), `lockSeg` (20 steps; `ds ++ [none]`,
   one trace entry), `nestedSeg` (29 steps, blocked), `emptySeg` (1 step, `Succeeded(())`).
4. Boundary predicate: `ops = replicate k lock ++ rest`, trace `replicate k (7, ())`.

## The tactic `sym_run n` (`Proofs/Phase8/SymRun.lean`)

- Goal `RunF cfg mm (envOfG (Mutex.dispatch.go seqU)) S T` or `RunF1`. Each step: normalize
  `dispatch cfg mm env ⟨S rt g, c, a, false⟩ nc na` to `.continue ⟨X', C', k, na, false⟩` with
  `rt g c a nc na` free; the state may not depend on the counters.
- The dispatcher `Mutex.dispatch.go seqU` becomes a local `G` with `hG` (one level) and `hLib`
  (lib-form id `2 * valToNat V + 1` → `goAtP`). The decoders `ML.ofId?`, `BLam.ofId?` inside the
  closures become locals `decM`, `decB` (copies `MP.callP`, `BP.callP` in `SeqEnv.lean`, equal to the
  originals by `rfl`/funext).
- Evaluation with `Kernel.whnf`; at a blocker (a `G` call, a decoder call, a stuck `decide`, a stuck
  `Decidable` instance, a test that simp decides) the tactic returns the innermost rewrite and
  applies it with one motive over the whole term.
- `Decidable` instances: rewrite the instance (to `isTrue h` / `isFalse h`) with
  `Subsingleton.elim`, not the `decide` value (its `Reflects` proof depends on the Bool). Sources of
  `h`: `rfl` for `a = a`, `beq_self_eq_true`, and the hypotheses of the goal (for the Semaphore
  segments, `h : m + 1 ≤ p`).
- Nat terms: after the normalization, a closed term that is not a literal becomes a literal in two
  steps (`e = r`, then `r = lit` closed).
- Stop: the first state equal to the normalized target, or the first state at `EndFiber` (target a
  metavariable).

## Failures and fixes (in order)

- Step 7 of lockSeg: memory explosion. `Bracket.callFn` ran `BLam.ofId?` on a symbolic id. Fix:
  decoders as parameters (copies in SeqEnv).
- Kernel type mismatch of `congrArg` through `brecOn` tuples. Fix: one motive over the term with
  the blockers replaced by their whnf; `(envOfG G).callV` normalized to `G 8`.
- `Simp.main` with default `methods := {}` used no simp lemmas. Fix: `Simp.mkDefaultMethodsCore #[]`.
- `e ≡ literal` check with a free variable inside a projection: unary counting in the kernel.
  Fix: two steps (above).
- `addDecl` is asynchronous; for a synchronous check use `Kernel.Environment.addDecl`.
- A structure literal over several lines inside these `do` blocks did not parse; one line works.
- Full module under lake: 10+ GB and killed. Two causes: (a) the segments used `abbrev envS`, and
  the tactic replaced the dispatcher only syntactically, so the kernel evaluated the real
  dispatcher; fix: `whnfR` on the env and an error if `G` is missing; (b) parallel elaboration;
  fix: `set_option Elab.async false`.
- A memory cap script that killed only `time` and `lake` left the `lean` child running (23 GB and
  14 GB orphans). Kill the whole process tree.
- `nestedSeg` stuck at `(map value ds ++ [none])[ds.length]?`: `Nat.le_refl` added to the simp set
  (discharger of `getElem?_append_right`).

## Not used

- No `split_ifs` (Mathlib only); `split` after `simp only [..., ite_self]`.
