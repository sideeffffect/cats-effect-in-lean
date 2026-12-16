#!/usr/bin/env bash
# Run the difftest runner without sbt start-up cost.
# Usage: difftest/run.sh [FILE.jsonl ...]   (no files: read stdin)
# The first call (or a call after a source change) builds with sbt and caches the class path.
set -euo pipefail
args=()
for a in "$@"; do args+=("$(realpath "$a")"); done
dir=$(cd "$(dirname "$0")" && pwd)
cp_file=$dir/target/classpath.txt
needs_build() {
  [[ ! -f $cp_file ]] || [[ -n $(find "$dir/src/main" "$dir/build.sbt" -newer "$cp_file" -print -quit) ]]
}
if needs_build; then
  mkdir -p "$dir/target"
  # Callers can start several run.sh at the same time (selftest.py, drive.py run_both).
  # Only one may run sbt: concurrent sbt starts fail on the sbt boot lock
  # ("waiting for lock on .../sbt.boot.lock", CI run 49663838712). The others wait, then reuse the file.
  exec 9>"$dir/target/classpath.lock"
  flock 9
  if needs_build; then
    # sbt can print terminal escapes (for example ESC[0J) after the class path line,
    # so select the class path line itself, not the last line.
    (cd "$dir" && sbt -batch -error -Dsbt.color=false -Dsbt.supershell=false "export Runtime/fullClasspath" < /dev/null \
      | sed 's/\x1b\[[0-9;]*[A-Za-z]//g' | grep -E '(\.jar|/classes)(:|$)' | tail -n 1 > "$cp_file.tmp")
    [[ -s $cp_file.tmp ]] || { echo "run.sh: could not read the class path from sbt" >&2; exit 1; }
    mv "$cp_file.tmp" "$cp_file"
  fi
  flock -u 9
  exec 9>&-
fi
# Identity hashes all equal (HotSpot `hashCode=2`): `ConcurrentHashMap` iteration (the
# `Supervisor` state) then follows insertion order, the same in every batch and JVM; with the
# default (a per-thread sequence) it depended on the earlier cases of the batch (track P7D,
# 2026-11-25: self-test prefix violations, CasesSuite failures of supervisor.jsonl on main)
# DIFFTEST_JAVA_OPTS: extra JVM options (selftest.py: C1 only, for short runs)
# shellcheck disable=SC2086
exec java ${DIFFTEST_JAVA_OPTS:-} -XX:+UnlockExperimentalVMOptions -XX:hashCode=2 -cp "$(cat "$cp_file")" cats.effect.difftest.Main "${args[@]}"
