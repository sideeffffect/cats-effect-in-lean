# Phase 8 batch 8.2, track G: notes (2026-12-14)

Own findings of track G (agent notes, source for wiki/methodology/phase8-search.md,
wiki/cats-effect/scheduler-model.md and wiki/cats-effect/semantics.md). Tool output: 
raw/project-decisions/2026-12-14-phase8-track-g-logs.md.

## Review batch 21 conditions

- C2 (CE-0141 facts). Checked in ~/Projects/cats-effect and with read-only `gh`:
  - Feature commit 1b503eeda7 (2022-03-03), "Implemented unhandled error reporting for orphan
    fibers". The check is `if (!callbacks(oc) && runtime.config.reportUnhandledFiberErrors)`
    (IOFiber.done). A fiber with a listener is not an orphan. A racePair loser has the race
    callback as its listener, so its error is not reported. This is consistent with the design.
  - typelevel/cats-effect#3151 is closed (2022-09-24). Its title is "Allow configuration of
    unhandled fiber error messages". It led to `reportUnhandledFiberErrors` (d4945c6a71, PR #3165).
    It is not about race losers.
  - Verdict: maybe_intended "Likely". The arguments against stay in the record (the callback is
    a no-op for a decided race; the error is lost when the user never joins).
  - The YAML `registry:` value of CE-0141 had an unquoted ": ". yaml.safe_load failed. Now quoted.
- C3 (fixed twin of CE-0141). Model/Step.lean stays unchanged (mirror). The new file
  Proofs/Phase8/RacePairReportFixed.lean (TwinChecks) wraps the scheduler: after each tickP step,
  it removes a slot-0 race callback (raceLeft/raceRight) from a fiber without an outcome when the
  race ContState already holds a result. Then `done` sees no callback and reports the error.
  Checks (decide +kernel): the fixed run reports E7 for the race case and the start case; v3.7.1
  does not report it in the race case; a succeeding loser is never reported (93 schedules); a
  failed loser that the user joins is not reported (exists a run, race and start).
  - Gotcha: a recursive def in a TwinChecks module compiles to a partial `_unsafe_rec`.
    check_heavy_module.sh rejects it ("partial constant"). Fix: write the fuel loop as
    `List.foldl` over `List.range fuel`.
- C4. latchsmoke 1500 runs without v0 variants on the wrong-function line: all wrong variants
  detected (CDL v1 148, v2 251, v3 231, v8 829, v5 1500; CB v1 623, v4 583, v2 5, race v3 38,
  v5 1386, v6 1001). memosmoke: ported the wrong functions of test/Phase6/MemoizeSmoke.lean
  (namespace 33). `get := fa` breaks getsAgree in 5000 of 5000 runs (newRef) and gives
  maxCounter 2 (atMostOnce).
- C5. bracketsmoke mode `bodypoll`: finalizers use the no-poll pool, bodies may apply a poll
  (entry 14 -> 15). 100,000 runs, 528 distinct inputs, 0 violations, 679 wrong-function breaks.
  The `*.noPoll` class (UserNoPoll) excludes every applied poll, also in a body. The doc comment
  "holds for most user code" was wrong; corrected in Props/Phase8/PollInFinalizer.lean.

## Gap search (8 entries without a tool after track E)

- New tools: twinsmoke, ressmoke, mrsmoke, fatalsmoke (tools/*/Main.lean, lean_exe). Each tool
  runs a wrong function and returns exit code 2 if it does not detect it.
- fatalsmoke: evaluates the 10 hypotheses of StepCheck.stepIdentity_of_check, per error code.
  It is not a proof for all codes.
- ressmoke: parts 1/2 use the witness environment W with an 11-entry user table (242 inputs);
  part 3 compares exact outcome sets for random closed `fa` trees.
- mrsmoke: seqSpec with random scripts (1..12 ops); noLostUpdate with variant 150 as the wrong
  function. Variant 150 is weakly detected (51 of 30,000): a lost update needs two updates of
  one key in a narrow window.
- twinsmoke: guaranteeIsGuaranteeCase (wrong function: finalizer `_ => unit`) and
  bracketFullIsKernelDefaultPureUse (wrong function: use throws). Exact outcome sets up to 3000
  states; over the bound = inconclusive. The pureUse wrong function is detected in few samples.
- No hit. No new bug record. CE-0142..CE-0149 unused.
