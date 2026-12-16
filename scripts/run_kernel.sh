#!/usr/bin/env bash
# Run one kernel over a Lean export (decision 57: paranoid-heavy.yml, one matrix job per
# kernel). The commands mirror `lake check --paranoid` in Lean v4.35.0
# (src/lean/lake/Lake/CLI/Check.lean, `bundledKernels`, `runExternalKernel`): same executables,
# same arguments, the same nanoda config file, LEAN_ABORT_ON_PANIC=1, in a bwrap sandbox.
#
# Kernels: default (via `lake check --from-export`: Lean's kernel plus the axiom check),
#          lean-paranoid, lean4lean, nanoda, con-leche, con-ron.
# Usage: scripts/run_kernel.sh <kernel> <export.ndjson>   (from the repository root)
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
kernel=${1:?usage: run_kernel.sh <kernel> <export.ndjson>}
export_file=$(realpath "${2:?usage: run_kernel.sh <kernel> <export.ndjson>}")
mkdir -p .lake
bin=$(lake env printenv LEAN_SYSROOT 2>/dev/null || true)
if [[ -z "$bin" ]]; then bin=$(dirname "$(dirname "$(lake env which lean)")"); fi
bin=$bin/bin

run() { # sandboxed, export readable, nothing writable but .lake and a private /tmp
  LEAN_ABORT_ON_PANIC=1 scripts/sandbox.sh "$@"
}

case "$kernel" in
  default)
    # Lean's own kernel and the axiom check (only propext, Classical.choice, Quot.sound);
    # `lake check` sandboxes the kernel itself
    lake check --from-export "$export_file"
    ;;
  lean-paranoid) run "$bin/leanchecker-paranoid" --silent --from-export "$export_file" ;;
  lean4lean) run "$bin/lean4lean" --import "$export_file" ;;
  # con-leche and con-ron use one worker per hardware thread by default; on the heavy export that
  # needed more than 48 GB locally and lost the 16 GB GitHub runner (paranoid run 43661358226).
  # `--jobs` sets only the number of check threads (same checker, same verdict), so run one.
  # `--progress` only logs each declaration and its start time (decision 86: shows in the job log
  # which declaration uses the time; con-ron on heavy shard 4 stopped at MapRefWitness.seq_sat_7).
  con-leche) run "$bin/con-leche" "--jobs=${CON_JOBS:-1}" --progress "$export_file" ;;
  con-ron) run "$bin/con-ron" "--jobs=${CON_JOBS:-1}" --progress "$export_file" ;;
  # nanoda: `num_threads` sets only the number of check threads (same checker, same verdict).
  # `lake check` uses 4; on heavy shard 5 (run 49555466426) that needed 16.4 GB locally and lost
  # the 16 GB runner; with 1 thread: 9.3 GB, 17.5 min (decision 86). So run one, as for con-*.
  nanoda)
    cfg=.lake/nanoda-config.json
    cat > "$cfg" <<EOF
{"use_stdin":false,"export_file_path":"$export_file","permitted_axioms":["propext","Classical.choice","Quot.sound"],"unpermitted_axiom_hard_error":false,"num_threads":${NANODA_THREADS:-1},"nat_extension":true,"string_extension":true}
EOF
    run "$bin/nanoda_bin" "$cfg"
    ;;
  *) echo "unknown kernel $kernel"; exit 2 ;;
esac
echo "OK: $kernel kernel accepts $export_file"
