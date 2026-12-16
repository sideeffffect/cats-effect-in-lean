#!/usr/bin/env bash
# Export the heavy proofs in shards (decision 86, paranoid-heavy.yml) and check the coverage.
#
# Needs every heavy module built (scripts/check_heavy_proofs.sh). For each planned shard i
# (scripts/heavy_shards.py):
#   1. shard-i.modules: the modules of the shard;
#   2. shard-i.decls: every constant of these modules (tools/HeavyDecls.lean, in the sandbox),
#      the explicit export roots (decision 69);
#   3. shard-i.ndjson: `leanexport <modules> -- <roots>` in the sandbox: the roots and the
#      closure of their dependencies;
#   4. scripts/check_export_scope.py: the export declares every root (review batch 8, gap 4).
# Then `heavy_shards.py check`: the shard ids are the planned ids, the union of the shard module
# lists is the full heavy module list, and the union of the shard roots contains the HeavyDecls list
# of all heavy modules (heavy-decls.txt). So no module and no constant drops out.
#
# Usage: scripts/export_heavy_shards.sh <heavy-modules.txt> <out-dir> <ids-json>
set -euo pipefail
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"
lake_bin=$(command -v lake)
mods_file=${1:?usage: export_heavy_shards.sh <heavy-modules.txt> <out-dir> <ids-json>}
out=${2:?usage: export_heavy_shards.sh <heavy-modules.txt> <out-dir> <ids-json>}
ids=${3:?usage: export_heavy_shards.sh <heavy-modules.txt> <out-dir> <ids-json>}
mkdir -p "$out"

mapfile -t mods < "$mods_file"
[[ ${#mods[@]} -gt 0 ]] || { echo "FAIL: no heavy modules in $mods_file"; exit 1; }
scripts/sandbox.sh "$lake_bin" env lean --run tools/HeavyDecls.lean "${mods[@]}" > "$out/heavy-decls.txt"
echo "all heavy modules: ${#mods[@]} modules, $(wc -l < "$out/heavy-decls.txt") constants"

mapfile -t shard_ids < <(python3 -c 'import json, sys; print("\n".join(map(str, json.loads(sys.argv[1]))))' "$ids")
[[ ${#shard_ids[@]} -gt 0 ]] || { echo "FAIL: no shard ids in $ids"; exit 1; }
for i in "${shard_ids[@]}"; do
  echo "== shard $i"
  python3 scripts/heavy_shards.py modules "$i" > "$out/shard-$i.modules"
  mapfile -t smods < "$out/shard-$i.modules"
  scripts/sandbox.sh "$lake_bin" env lean --run tools/HeavyDecls.lean "${smods[@]}" > "$out/shard-$i.decls"
  mapfile -t roots < "$out/shard-$i.decls"
  echo "shard $i: ${#smods[@]} modules, ${#roots[@]} export roots, $(wc -c < "$out/shard-$i.decls") bytes of names"
  scripts/sandbox.sh "$lake_bin" env leanexport "${smods[@]}" -- "${roots[@]}" > "$out/shard-$i.ndjson"
  ls -l "$out/shard-$i.ndjson"
  python3 scripts/check_export_scope.py "$out/shard-$i.ndjson" "$out/shard-$i.decls"
done
python3 scripts/heavy_shards.py check "$mods_file" "$out/heavy-decls.txt" "$out" "$ids"
