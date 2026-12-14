# Review batch 19 notes (2026-12-14)

Source: review/2026-12-14-review-batch-19.md (independent reviewer; reading only; ran only read-only `gh run list`/`gh run view` and `python3 scripts/check_wiki.py`). Reviewed commit `e9ee862` (tracks H and A of Phase 7 batch 7.3). Do not edit.

- 10 entries: 10 FAITHFUL (track H: 5 open statements, `std.Hotswap.noDeadlock` refuted by CE-0100; track A: 4 open statements). Low strength: `std.Hotswap.swapOrder`, `std.AtomicCell.implTwin`.
- Batteries complete: track H 20/20 rows, track A 46/46 rows (6 meaningless with reasons), all kernel.
- Blockers: none. Gate batch 7.3: PASS on condition C1 (CI green on `e9ee862` incl. `heavy-proofs` for the 5 track A modules; run `49198772255` queued at review time).
- Flag 1 (default mix of `tpl_hs`): no violation. The removed shapes agree on both sides; they were removed from the default mix for the self-test bound `COV_MAX_STUCK = 0.25`, which was not changed. Boosted runs and the golden file keep the late CE-0100 shape. C4: add the scenario D shape (unjoined `get` concurrent with the close) as a golden case.
- Flag 2 (CE-0100 scenario D, no kernel run): not a gate item; the refutation rests on run `ref` (scenario A). The registered harness cannot express D (it joins every fiber before the close). C3: fix the yaml sentence "the model can express it"; commit the 0/40 control.
- Flag 3 (`std.Hotswap.apply`, `create` excluded → modelled): justified. The old "trivial shim" reason was wrong (`create` builds its own `swap` and `get`); the refuted entry names both rows and quantifies over kinds 2 and 3.
- Flag 4 (`implTwin` without a wrong-function row): not HOLLOW. Both-sided variants meet any twin statement; the companion `acSeqSpec` rejects the battery for both implementations. C2: name the companions; add a one-sided variant and a kernel refutation (one-fiber schedule-independence lemma or closed-state certificate).
- Flag 5: track H heavy modules are green in paranoid run `49146449818` on `968c2c2` (6 kernels). Track A heavy modules have no CI result yet (C1).
- Flag 6 (CE-0100 record): good quality; priority medium justified by scenario D (Scala evidence only). C5: the wiki still says "Priority low" in the CE-0100 section.
- Low notes: `ci.yml:79` redirection in the middle of the arguments (works); `fiberOk` accepts `NoSuchElementException` for every fiber op of kinds 2/3 and the wiki does not explain it; track A battery runs on `AsyncImpl` only.
- Rule: a twin statement cannot reject a wrong function that both twins share. Name the absolute companion, and give one kernel refutation of a one-sided variant (it needs a claim over all schedules of the other side).
