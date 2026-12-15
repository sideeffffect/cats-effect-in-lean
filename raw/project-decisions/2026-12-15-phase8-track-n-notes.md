# Phase 8 batch 8.6, track N: new candidates in modelled areas (2026-12-15)

Source: own work of the track N agent on branch `feat/phase8-batch6-track-n-candidates` (base `e9aae65`), Cats Effect v3.7.1 source at `~/Projects/cats-effect`, scala-cli runs, Lean kernel checks.

## Candidates (ranked: value, feasibility)

| # | Candidate | Source | Value | Feasibility | Outcome |
|---|---|---|---|---|---|
| N1 | `parTraverseN`: when the root completes, every started worker is finished | twin of `parTraverseN_` (`GenConcurrent.scala:263-337`), `parTraverse`, and of its own cancel path (`GenConcurrent.scala:145-249`, `:160-163`, `:197-203`, `:245`); commit `a127f71f5b` | high | high | refuted, CE-0142 |
| N4 | `io.guaranteeCase(f) <-> IO.unit.bracketCase(_ => io)((_, e) => f(e))`, "This equivalence always holds" | `IO.scala:516-518` (also `:490` for `guarantee`/`bracket`) | medium | medium | open, no counterexample |
| N2 | `parTraverseN_(f)` outcome = `parTraverseN(f).void` outcome | `GenConcurrent.scala:263-337` | high | low: `parTraverseN_` not mirrored (mirror + 50k difftest needed) | deferred |
| N3 | `IO#guaranteeCase` vs kernel `guaranteeCase`: finalizer error in the error case | `MonadCancel.scala:365-372`, commits `40a7dde791`, `4764d05e48` | low | high | deliberate (IO reports, kernel drops); not stated |
| N5 | `parTraverseN`: no task starts after an error | `GenConcurrent.scala:137-138` | low | — | deliberate: `IOSuite.scala:1671-1715` accepts a worker that starts and is then canceled |
| N6 | `Resource.both` passes the `ExitCase` to both sides | `Resource.scala:248-258` | medium | low (cost) | 6 probes on the real library match the doc (`spikes/resource-both/Probe.scala`: useErr, rightAcqErr, rightAcqCanc, leftErrRightCanc, leftCancRightErr, outerCancel); not registered |
| N7 | `Queue.unbounded` with capacity `Int.MaxValue` | — | — | — | track Q area; not touched |

## N1: CE-0142

- Statement `Props/Phase8/ParTraverseFinalizers.lean` (harness namespace 150): `f(a) = (emit Start(a) *> cede^k *> base).onCancel(emit Fin(a))`; base: `IO{emit Done; v}`, `IO{emit Done; throw e}`, `canceled`, `never`. Claim: root done implies count Start(a) <= count Done(a) + count Fin(a). All `n >= 1`, inputs, tables, `HashSet` orders, schedules.
- Refutation (kernel, `decide +kernel`, fuel 150, 5 s, 1.2 GB): `n = 2`, `f(1) = never`, `f(2) = cede *> raise E3`.
- Fixed twin `Model/ParTraverseFixed.lean` (namespace 151), after upstream PR #4736: `k3` wraps the traverse with `handleErrorWith(cancelAll *> joinAll *> raise)` and `onCancel(cancelAllAndJoin)`; `ifCan` cancels without `start`. Approximation: PR uses `guaranteeCase`; the difference is only the mask of `joinAll`. Kernel runs: v3.7.1 breaks, fixed meets on the error and the cancel path (13 s, 1.3 GB).
- `lake exe ptfinsmoke 20000 0`: 1377 patterns, 164 seeds with no preemption; 17,210 completed; v3.7.1 668 violations, fixed 0; outcome claims of Phase 6 statements 5–7 0 broken. `ptfinsmoke 20000 5000000`: 1308 patterns, 17,240 completed, 677 and 0. Earlier 300 runs: 12 and 0.
- Reproducer `reproducers/CE-0142`: value = sibling finalizer done; A (`parTraverseN_`, error, at return) = true, B (`parTraverseN`, error, at return) = false, C (`parTraverseN`, self-cancel, after join) = true (control: the finalizer runs); REPRODUCED on 3.7.1, 3.7.1-89-de84c01 (series/3.x), 3.7.1-15-2f94201 (series/3.7.x).
- Duplicate: upstream PR #4736 (open, 2026-12-05) fixes exactly this. Related: #4451, #4702, #4434, #4262.

## N4

- First form had `WellFormed lib [] env (bracketCaseIO …)` as a hypothesis. The witness showed it is never true: `bracketCaseIO` names `BLam.constThis` (library closure, odd id) inside the `bfBody` closure, and `WF.availD` makes a library closure reference available only if held. So the first form was vacuous. Restated: `UserFnOK use`, `UserFnOK rel` (even id, `WF.capOK` with no held handle). This is stronger, not weaker.
- Witness (`Proofs/Phase8/GuaranteeCaseBracketWitness.lean`, 30 s, 2.4 GB): both sides `{Errored(E2), out [3]}`; wrong `rel = _ => unit`: `{Errored(E2), out []}`.
- Real library (`spikes/guaranteecase-bracket/Smoke.scala`): 300 seeds base 0: 1500 same, 0 diff, wrong 86 of 150; 4000 seeds base 100000: 20,000 same, 0 diff, wrong 1152 of 2000.
- Model: `twinsmoke 300 0 3 guaranteeCaseIsUnitBracketCase`: 284 equal, 0 different, 16 inconclusive, 0 hypothesis failures; wrong rel 17 different of 30.

## Incidents

- `pkill -f "ptfinsmoke 20000 0"` matched and killed the calling shell (exit 144). Rule kept since: kill only known PIDs.
- `difftest/py/selftest.py` failed once on its 60 s time limit (87 s) at machine load 11.9; difftest files not changed.
