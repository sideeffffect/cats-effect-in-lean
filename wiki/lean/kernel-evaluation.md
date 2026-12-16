# Kernel evaluation of the model

> Sources: own spike `spikes/kernel_eval/` (toy fiber interpreter), Lean v4.35.0, 2026-11-10; Lean reference manual (decide, cbv, decide_cbv); Lean source `Lean/Meta/Tactic/Cbv/Main.lean`, `Lean/Meta/Sym/Simp/SimpM.lean` at v4.35.0
> Raw: [Track Q9 notes](../../raw/project-decisions/2026-12-16-phase8-track-q9-notes.md), [Track Q7 notes](../../raw/project-decisions/2026-12-16-phase8-track-q7-notes.md), [Track Q notes](../../raw/project-decisions/2026-12-15-phase8-track-q-notes.md), [Kernel-eval spike notes](../../raw/lean-tooling/2026-11-10-kernel-eval-spike-notes.md); [decide / cbv / vcgen](../../raw/lean-tooling/lean-reference-tactics-decide-cbv-vcgen.md); [Local experiments](../../raw/lean-tooling/2026-11-10-local-experiments-lean-v4-35-0.md); [Track P7D mirror notes](../../raw/cats-effect/2026-11-25-track-p7d-mirror-notes.md); [Track P proof notes](../../raw/project-decisions/2026-12-14-phase8-track-p-proof-notes.md)

## Overview

Refutations must be checked without `native_decide`. Phase 0 step 3 built a toy fiber interpreter (fuel, structural recursion, explicit scheduler) and measured kernel-checked evaluation.

Answer (confidence 0.85): **yes, refutations can be checked by brute evaluation.** A refutation needs one concrete schedule. Its check costs almost nothing: a 5,000-step run checks in about 6 s with `decide +kernel`. For "all schedules up to depth k" proofs, use `decide_cbv` on a `Bool` checker plus one soundness lemma. `decide_cbv` memoizes equal states, so its cost grows with the number of distinct states, not with the number of schedules.

## Tactics compared (v4.35.0)

| Tactic | How it evaluates | Best for |
|---|---|---|
| `decide +kernel` | Kernel reduction only, once | One concrete run (fastest, least memory) |
| `decide`, `rfl` | Elaborator `whnf` first, then kernel | Same results, 1.5–2.5× slower than `+kernel` |
| `decide_cbv` | Call-by-value rewriting with equation lemmas; hash-consed cache; proof checked by the kernel | Enumeration of schedules; well-founded definitions |

All four give only standard axioms. The toy needed only `propext` (and `Quot.sound` for the soundness lemma).

## Size limits (60 s, 8 GB)

| Task | Tactic | Limit found |
|---|---|---|
| One schedule, 2–3 fibers | `decide +kernel` | ≥ 5,400 steps in 6 s / 1.1 GB. Needs `set_option maxRecDepth 100000`. |
| One schedule | `decide_cbv` | 4,815 steps in 48 s / 2.8 GB. Needs `set_option cbv.maxSteps` (the default 100,000 passed 783 steps and failed at 2,415). |
| All schedules, plain kernel | `decide +kernel` | About 65,000 paths: depth 16 with 2 choices (33 s / 6 GB), depth 8 with 4 choices (19 s / 3.9 GB). Doubles per extra step. |
| All schedules, memoized | `decide_cbv` | About 15,000–25,000 distinct (depth, state) pairs. 2 fibers: depth 100 (1.3e30 paths) in 11 s. 3 fibers: depth 20 in 20 s; depth 30 (48,319 pairs) takes 158 s / 7 GB. |
| Find a witness by search | `decide +kernel` on a DFS | Depth 15, 4 choices: 3.4 s. Gives a `Bool`, not an `∃`. |

The toy states are small. Real `IOFiber` states are larger, so expect lower limits. Measure again on the Phase 2 model.

## Proof shapes that work

1. **Concrete run**: `summary (run code 51 sched init) = some v := by decide +kernel`.
2. **Refutation**: `theorem p_refuted : ¬ P := by intro h; have := h witnessSched (by decide) (by decide); revert this; decide +kernel`. Find the witness with `#eval` of a search function, then paste the list into the proof.
3. **Bounded ∀ schedules**: a `Bool` checker `forallSched k s` (structural on `k`), one generic lemma `forallSched_sound : forallSched k s = true → ∀ l, l.length ≤ k → (∀ c ∈ l, c ∈ cs) → P (exec l s)`, and `decide_cbv` for the checker. The lemma is 15 lines and is written once. So **enumeration needs one soundness lemma per checker**, not a proof per property.

Unbounded properties (all schedules, all depths, liveness) still need proofs by lemmas. Kernel evaluation only covers bounded statements.

## Design rules for a kernel-evaluable model

- **Recursion**: `step` is not recursive (one transition per call). Loops (`run`, checkers) are structural on a `Nat` fuel or depth, or on the schedule list. No `partial def`. No well-founded recursion: `decide` fails on it, and `decide +kernel` worked at 783 steps but failed at 4,815.
- **Data**: plain inductives and structures with derived `DecidableEq`. `Nat` for ids, tags, fiber ids, continuation ids. `List` for stacks and fiber tables. `Array`, `Fin`, `String` reduce but give no speed-up and add proof terms. No `Float`, no `HashMap`, no `IO`/`ST`.
- **User code**: a structure of functions (`Code`) passed as a parameter works with kernel reduction. First-order ids (`Nat`) for continuations keep `Prog` decidable.
- **Program builders**: avoid id collisions in continuation tables (the toy reserves id ranges).
- **Options in proof files**: `maxRecDepth` for long runs; `cbv.maxSteps` for `decide_cbv`. Do not change `maxHeartbeats` globally in the library; set it per declaration if needed.
- **Avoid in checkers**: explicit deduplication by `DecidableEq` (slow in the kernel); `decide_cbv` does the sharing for free.
- **Out of fuel** stays a separate `Result` case; checkers must treat it as "no claim", never as a CE outcome.

## Long runs in chunks (track P7D, 2026-11-25)

A `decide +kernel` check of a long scheduler run costs memory per micro-step (Dispatcher: 25-60 MB;
a 389-step run: 10 GB, over the 8 GB limit). Split the run: the state between two tasks
(`Sched.cur = none`) prints with `Repr` as a parsable term (a state inside a task does not parse);
one module per chunk proves `runSchedStateP … d cs S_i = S_{i+1}` from a literal `S_i`, and
`runP_add` (`runSchedStateP (a + b) cs s = runSchedStateP b (cs.drop a) (runSchedStateP a cs s)`,
`Proofs/Phase7/DispatcherCommon.lean`) composes them. The first chunk is the expensive one (resource
allocation); from a literal state 200 steps cost 2.9 GB. Generator: `tools/DispRuns/gen.py`. Also:
`decide +kernel` on a statement with a `let` timed out in the elaborator; repeat the term instead.

## Free variables and closure ids (track P, Phase 8)

Found while proving `syncHandoff` for every element `x` (2026-12-14, [Phase 8 proofs](../methodology/phase8-proofs.md)):

- **No GMP with free variables.** The kernel does not use GMP Nat arithmetic on a term with a free variable. `syncObjId (List.length ((fun _ => []) x)) = 2357796308303413385` ran to 14 GB; the same with `syncObjId 0` checked in 1.5 s. Print closure ids as `2 * valToNat (V) + 1` (V the captured value), so the kernel compares ids by structure.
- **Keep the user env abstract.** Replace `henv` by a local `E` with call hypotheses, evaluate up to each `E.callV id`, rewrite the call with the codec roundtrip lemma, and apply the proof to `henv` at the end. `isDefEq` with `henv` unfolded explodes.
- **Guided search, not full normalization.** Kernel whnf plus a search guided by the expected state works. Full normalization re-evaluates shared subterms; Meta `whnf` is too slow.
- **`set_option Elab.async false`** for a file with many heavy theorems: 65 parallel elaborations used 14 GB, sequential 1.8 GB.
- A generic one-step lemma with a free continuation made the kernel branch on a symbolic result (14 GB). Prove fixed states instead.

## Symbolic runs over families (track P2, Phase 8)

Found while proving `mutexSeqSpec` for every script (2026-12-14, [Phase 8 proofs](../methodology/phase8-proofs.md), tactic `sym_run` in `Proofs/Phase8/SymRun.lean`):

- **Keep every decoder abstract.** A closure that decodes a function field (`BLam.ofId?`, `ML.ofId?`) on a symbolic id `2 * valToNat V + 1` makes the kernel compute `% 2` on a partly unknown number; memory explodes. Use copies with the decoder as a parameter, and rewrite each decoder call with a lemma.
- **Unfold an environment abbreviation first.** If the tactic finds the dispatcher only by syntax, an `abbrev` of the environment hides it and the kernel evaluates the real dispatcher (10+ GB). Unfold with `whnfR` and fail when the dispatcher is not found.
- **Rewrite with one motive.** A rewrite lifted blocker by blocker through dependent terms (`brecOn` tuples, `Decidable` = Bool plus a `Reflects` proof) is ill-typed. Return the innermost rewrite and rewrite the whole term once.
- **Rewrite the `Decidable` instance, not `decide`.** Replace a stuck instance by `isTrue h` / `isFalse h` with `Subsingleton.elim`. A hypothesis of the goal can supply `h`.
- **Two steps to a literal.** A closed Nat term that the kernel reaches through a projection of a term with a free variable: prove `e = r` (structure), then `r = lit` (closed). A direct `e ≡ lit` counts in unary (no GMP with free variables).
- **`Simp.main` needs methods.** With the default `methods := {}` it applies no simp lemma; pass `Simp.mkDefaultMethodsCore #[]`.
- **Synchronous kernel check.** `addDecl` in `MetaM` is asynchronous; `Kernel.Environment.addDecl (← getEnv).toKernelEnv (← getOptions) decl` checks at once (debugging only).
- **`set_option Elab.async false`** again: four heavy segments in one module used more than 10 GB in parallel and 2.0 GB one by one.
- **Memory caps must kill the whole process tree.** Killing `lake` leaves the `lean` child running.
- **Hypotheses decide branches.** The model `if n ≤ permits` reaches the kernel as `Bool.rec … (decide (m + 1 ≤ p))`. With `h : m + 1 ≤ p` (or `¬ …`) in the goal, rewrite the instance to `isTrue h` (`isFalse h`). Name such a hypothesis `_h`: only the tactic uses it, and the unused-variable linter warns (`--wfail`).
- **A match on a constructor with a free variable** (`(SOp.rel (m + 1)).tag`) does not reach a literal by the closed-term rule. Use Meta `whnfD` for it, never the kernel whnf: the kernel whnf of `ds.length + 575633280925833` counts in unary (9.4 GB). Skip Nat arithmetic heads and terms with `valToNat` or a power (Meta whnf logs "exponent … exceeds the threshold", a warning).

## Symbolic runs with user functions and cede (track P3, Phase 8)

Found while proving `acSeqSpec` (2026-12-14, [Phase 8 proofs](../methodology/phase8-proofs.md#track-p3-user-functions-and-cede-atomiccell)):

- **State `n + 1` as `Nat.succ n`.** The kernel whnf of `j + 1` inside a value gives `Nat.add._f 0 PUnit.unit j` (structural-recursion internals). A match on `.effStep (j + 1) …` then does not reduce. The same lemma with `Nat.succ j` reduces. After `cases j`, rewrite `hf` with `Nat.add_one`.
- **A free id needs a hypothesis.** A user call `G k f` with `f` free is stuck; an equation hypothesis `BH.ofId? f = some h` rewrites the decoder, and `¬ isLibId f = true` decides the lib/user test.
- **Unify the context from the run.** For a segment through a loop, run to the loop state with a metavariable target, then `refine RunF.trans (cfLoop ⟨_, …, _⟩ …) ?_`: the elaborator unifies the 17 fields of `LoopCtx` with the reached state. No printed state is needed.
- **Cost.** A segment with a lock (`lock.surround`) is about 25 s; an `eval*` segment with both `j = 0` and `j + 1` cases about 75 s; one module of 23 segments 20–21 min and 2.0 GB.

## Symbolic runs of one fiber among several (track Q, Phase 8)

- `msym_run n` (`Proofs/Phase8/MSymRun.lean`) is the `sym_run` driver with `MStep` proofs (no `chkRun`): the other fibers and the heap are free variables. With an explicit target it stops at the first state equal to the normalized target.
- `msym_eq` proves one equation with the same normalizer. Use it for `resume`: `asyncContinueSuccessfulR` runs `succeededK` through all continuations inside one call.
- Hypothesis rewrites match only the exact blocker. A projection of a free structure (`c.outcome`) does not match: write the value as an update (`{ c with outcome := some oc }`).
- A multi-line structure literal in a `do` block `let`, or `{ x with a := .., b := .. }` over two lines in a theorem statement, can fail to parse ("expected '}'"). Put it on one line or in a `def`.

## Queue decoder and child segments (track Q2, Phase 8)

- Keep a decoded object id free. With `o = objId k cap s` and a free `cap`, the kernel evaluates `Obj.ofId? o` by the pairing arithmetic of `valToNat` (33 GB in a symbolic run; more than 13 GB even for a `rw` proof of `famOf (objId k cap s) = some .abs`, because the kernel compares the unfolded match with the goal by lazy delta). Use a free `o` with the decoder equations as hypotheses, and prove the equations once for the real id (`QueueDec`), with `famOf` derived from `Obj.ofId?` on a free id.
- An explicit target that holds `scriptIO o 0 rest` (free `rest`) does not match the run: the run has the kernel form `List.rec ... rest`. Run to a metavariable for the exact step count, then `cases rest <;> rfl` (`QueueChild.chain_eq`); plain `rfl` fails because the `brecOn` form and the plain `List.rec` are not definitionally equal for a free list.
- A value `listV (a :: q)` in the state blocks: the kernel unfolds `unlistV` by structural recursion before `unlistV_listV` can match. Use a free state value with a decoder hypothesis (`St.ofVal? sv = some ...`).

## Queue segments and the autoImplicit trap (track Q3, Phase 8)

- `autoImplicit` binds an unknown name (for example `intMax` without `QueueFactory.`) as a new variable; the statement changes and `rfl` can hang. Use `set_option autoImplicit false` in proof modules.
- Do not prove `rootIO k … = <restated closure>` by `rfl`, and keep `cap` free: closure ids with large numbers (`intMax`) make Lean evaluate `valToNat` (hang or huge terms). Unfold `rootIO` and `QueueFactory.newIO` with `simp only`.
- A stuck `decide P` is decided by a hypothesis `¬ P` in the goal.
- Exact end states: run `msym_run_q n` to a metavariable target, then `cases rest <;> rfl`; when the normal forms differ (`List.rec` vs `scriptIO`), use `Eq.trans` with a metavariable and `msym_eq`.
- Source: [track Q3 notes](../../raw/project-decisions/2026-12-15-phase8-track-q3-notes.md).

## Family chains and `fsym_run` (track Q4, Phase 8)

- `fsym_run n` proves an `FChain` (states as functions of a frame) with one symbolic run, then proves the transparency of each family by `isDefEq`. The error names the first family that is not transparent: that is the step after an allocation, the cut position.
- `fsym_state S k` (also `_c`, `_h`, `_pre`) defines the family after `k` steps, or at `IO.endFiber`; `_c`/`_h` turn `conts.length`/`handles` into a free index; `_pre` adds precondition facts.
- Do `obtain` on a hypothesis before a target metavariable is created; after it, the metavariable is delayed.
- Do not destructure a hypothesis in a definition body made by a tactic: `And.casesOn hq` does not reduce for a free `hq`.
- A free child entry `w.c` with the fact `w.c.outcome = none`: the run writes `{ c with outcome := none, ... }`; state the target frame with the same field.
- A recursive tactic helper (`def` on `Nat`, even structural) gets `<f>._unsafe_rec` (partial) in Lean 4.35, and `check_heavy_module.sh` rejects it. Write it with `fuelFix` (`FuelFix.lean`).
- Source: [track Q4 notes](../../raw/project-decisions/2026-12-15-phase8-track-q4-notes.md).

## Frame forms and `fsym_step` (track Q5, Phase 8)

- `fsym_run` uses precondition facts only for blockers of the dispatch. A fact about a frame field that the step copies into a data field of the result (the callbacks list that `done` folds) is not used: the step "depends on the counters". Prove such a step with `fsym_step` (one symbolic step for an `MStep` goal) after `obtain` of the frame and `subst` of the fact.
- Before `fsym_step`, clear hypotheses of the form `c = { c with ... }`: the rewriter uses them as equations and loops (recursion depth).
- `rw [h]` with `h : specOp r q op = none` inside the dependent match of `specRun` loses the inner `match op`; use `cases op <;> simp only [specRun, h, ...]`.
- Record update of an application: write `let f := g x; { f with ... }`; `{ g x with ... }` does not parse. A structure literal inside `fun φ => (..., ...)` in a theorem type gave a parse error; a helper `def` avoids it.
- A transparent family gives `F w = setC (F w) w` (`FamFrame.trC_eq`): its shared fields are the frame's. So only steps into a non-transparent (cut) family change shared fields.
- Source: [track Q5 notes](../../raw/project-decisions/2026-12-15-phase8-track-q5-notes.md).

## Coupling proof (track Q6, Phase 8)

- Classify a fiber's position by an inductive of segments with a rank and strong induction (`Nat.strongRecOn`) with `onF_next`; `cases` on a concrete `FChain` fails.
- A state that writes the fiber's own heap cell is not transparent. Give it a separate invariant case (one `MStep` to a suspended state with field equalities) instead of a `TrC` family.
- A section `variable (h : …)` used only in a theorem's proof is not included: write `include h in`. A `def` includes it from its body.
- `rcases h with ⟨d⟩ | ⟨d⟩` does not destruct `Nonempty`; use `rcases h with h | h`, then `obtain ⟨d⟩ := h`.
- Implicit-first structures: `RB o g` misparses when `o` is implicit; write `RB (o := o) g`.
- `simp` with `hn : ¬ q.length < cap` after `q = a :: q'` leaves `cap ≤ q'.length + 1`: derive it first (`simp at hn; omega`).
- Source: [track Q6 notes](../../raw/project-decisions/2026-12-15-phase8-track-q6-notes.md).

## Async queue chains (track Q7, Phase 8)

- A run that compares a function of a free list (`decide ((bufOf v 0).length < cap)`) does not reduce. Keep the cell value free (`bv`, with `hb : unlistV bv = some q`) and give the comparison as a hypothesis in the exact form of the run: `((unlistV bv).getD []).length < cap`. The tactic matches hypotheses by `isDefEq`.
- `fsym_run_q n` with a metavariable target needs the exact step count. "step k does not continue" means `n = k`. "family k not transparent" can also mean `n` is too high (the Async root start needs 3 steps, not 4).
- End states with `listV (q ++ [x])` come out in kernel form (`List.rec …`). `rfl` and `with_unfolding_all rfl` fail. Use `simp` with the definitions, then induction on `q` and `congrArg (Val.pair a') ih`.
- A tactic macro that names local hypotheses (`rest`, `hb`) needs `set_option hygiene false in`. A doc comment before `set_option … in macro` is a parse error; use `--` comments.
- Source: [track Q7 notes](../../raw/project-decisions/2026-12-16-phase8-track-q7-notes.md).

## Ranked progress (track Q8, Phase 8)

- A progress proof over `outcomesP` (there is a halting run) needs a measure. `MultiFiberProg`: rank `Nat × Nat × Nat`, lexicographic, with `RkLt` written out by components; prove the cases with `omega`. `simp` on `Prod.Lex` made no progress.
- An auto-yield can keep the rank only when `autoCedeIters ≤ cancelationCheckThreshold`; after a resume the counters are 512 and 1024, so this holds. `omega` does not see `({} : Config).cancelationCheckThreshold`: write `show a ≤ 512` first.
- `rcases` does not unfold a definition (`SChg`, `RootStep`) unless it is the last pattern. Use nested anonymous-constructor patterns.
- No Mathlib, so no `convert`: rewrite the hypothesis, then `exact`.
- A spec lemma over `List.replicate (intMax + 1) …`: induction on `n` with the invariant `q.length ≤ c`. `intMax` is never evaluated.
- Source: [track Q8 notes](../../raw/project-decisions/2026-12-16-phase8-track-q8-notes.md).

## Strict trace reading (track Q9, Phase 8)

- A filtering decoder (`events` = `filterMap`) is not injective, so an invariant over it cannot give trace equality. A total decoder with a junk tag (`decEv`: non-event value → tag 8) has the same cons lemma shape, so the switch in the Q6/Q7 invariants was a rename; injectivity then needs only "no spec tag is 8".
- `simp [Op.adds] at h` made no progress on `q.length + (op :: rest).countP Op.adds ≤ c` inside a theorem defined by pattern matching. `rw [List.countP_cons] at h` first, then `simp [Op.adds] at h`.
- One tactic line settles every case of a spec-op fact: `cases op <;> cases r <;> cases q <;> simp only [specOp] at h <;> (repeat' split at h) <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨h1, -⟩ := h <;> subst h1 <;> simp`.
- Changing the light spec file (`Props/Phase7/Queue.lean`) rebuilds every Queue heavy module (about 2 min for the Q tower, from a copied `.lake` of the same commit).
- Source: [track Q9 notes](../../raw/project-decisions/2026-12-16-phase8-track-q9-notes.md).
- Track Q10: the same rebuild took 7.5 min under load from parallel tracks (`QueueAsyncFam` alone 313 s). A new heavy module that only reuses proven cases (`QueueTwinSeqFinite`) builds in under 1 s. Source: [track Q10 notes](../../raw/project-decisions/2026-12-16-phase8-track-q10-notes.md).

## Open points

- `decide_cbv` memory grows with state size (7 GB at 48,000 three-fiber states). Large real states may need a compact state encoding or symmetry reduction.
- `lake check` replays the kernel check; `decide_cbv` proofs are large terms. Measure `lake check` time on Phase 2 proofs.
- Measured on the Phase 2 model (2026-11-10): a 2-fiber run of about 40 steps costs 45 ms under `decide +kernel`. The plain enumerator (`Model/Enum.lean`) reaches depth 5 (364 runs) in 16 s with `decide +kernel` and depth 6 (1,093 runs) in 14 s / 2 GB with `decide_cbv`. It does not share run prefixes; a state-level DFS would. Proofs with free `env`: `rfl` evaluates runs that never call user code ([Outcome sets and `Eqv`](../semantics/outcome-equivalence.md)).

## See Also

- [Certificate checks of closed state sets](certificate-checker.md) (linear-time closure check of an untrusted certificate; cost per state in the real model, chunking)

- [Outcome sets, `Eqv` and the IO laws](../semantics/outcome-equivalence.md)

- [Lean v4.35.0 toolchain](toolchain-v4-35.md)

- [Phase 8 proofs (tracks P, P2, P3)](../methodology/phase8-proofs.md) (fixed run with a free value, `step_norm`; symbolic runs over families, `sym_run`; user functions and cede, `sym_run_ac`)
- [Proof hygiene and agent tooling](proof-hygiene-and-agent-tooling.md)
- [Modeling approaches for CE3 in Lean](../semantics/modeling-approaches.md)
- [Project plan](../methodology/project-plan.md)
