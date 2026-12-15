# Paranoid heavy runs hit their job time limits (review 26, condition C2)

Date: 2026-12-15. Source: `gh run view` on the two runs.

## Run 49405971454 (55fc368, workflow_dispatch)

| Job | Result | Time |
|---|---|---|
| Heavy proofs export | success | 2 h 46 min |
| Kernel default | success | 2 h 12 min |
| Kernel lean-paranoid | success | 3 h 30 min |
| Kernel lean4lean | success | 2 h 36 min |
| Kernel nanoda | success | 50 min |
| Kernel con-leche | success | 5 h 16 min |
| Kernel con-ron | cancelled | 5 h 50 min (= `timeout-minutes: 350`) |

Five of six kernels accept the heavy export of 55fc368. con-ron did not finish in 350 min. No kernel rejected a constant.

## Run 49453187738 (8e5ffce, workflow_dispatch)

| Job | Result | Time |
|---|---|---|
| Heavy proofs export | cancelled | 3 h 0 min (= `timeout-minutes: 180`) |
| Kernel jobs (6) | skipped | — |

At 8e5ffce, track K moved 14 modules from the default target to HeavyProofs. The heavy build plus export now takes more than 180 min. No kernel ran.

## Consequence

- C2 is closed: the per-kernel results are recorded here.
- C3 is at risk: the weekly `paranoid-heavy.yml` run on 2026-12-20 will also hit the 180 min export limit, and con-ron will hit the 350 min limit. A hosted runner job cannot run longer than 360 min, so a larger timeout is not a fix.
- Fix direction (decision 86): split the heavy modules into shards. Each shard has its own export job and its own kernel jobs. The union of the shards must still cover every heavy module and every constant (the export scope check stays per shard and a new check proves that the shards cover the full module list). This keeps the gate the same; it does not weaken it.
