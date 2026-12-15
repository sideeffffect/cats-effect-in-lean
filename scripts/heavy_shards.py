#!/usr/bin/env python3
"""Shards of the heavy proofs for paranoid-heavy.yml (decision 86).

One export of all heavy modules is too slow for one kernel job: con-ron did not finish it in
350 min (run 49405971454). So the workflow exports the heavy modules in shards, and each kernel
checks each shard in its own job.

Plan (`plan`):
- A unit is a heavy root (`lean_lib HeavyProofs`) with its heavy import closure. Two roots are one
  unit when the closure of one holds the other (for example `ACSeqSpec` holds `ACSeqK0`), so an
  aggregating root is never far from its parts.
- The units go to COUNT shards, largest first, each to the shard whose cost grows least. The cost
  of a shard is the sum of the weights of its modules (the union of its units' closures). A weight
  is the build time in seconds of the module in the sandboxed CI build (scripts/heavy_weights.json,
  from runs 49405971454 and 49453187738); a module without a weight counts DEFAULT_WEIGHT.
- ISOLATED roots: the unit of each gets a shard of its own, before the COUNT balanced shards
  (shard ids 0, 1, ...). Run 49555466426 found one kernel that cannot finish on each of these
  units on a hosted runner (nanoda on the ACSeq family: more than 20 GB with one thread; con-ron
  on the `decide +kernel` witnesses of MapRefWitness: more than 118 min for one). Alone in a
  shard, such a unit makes only that one kernel job fail, and every other module still gets a
  verdict from all six kernels. Nothing is skipped: the kernel stays in the matrix for that shard.
- A module that two units of different shards share is in both shards (it is checked twice).
- The weights change only the balance, never the coverage: `plan` fails unless the union of the
  shards is the full heavy module list.

Check (`check`), after the export job wrote, for each shard i, `shard-i.modules` (the modules),
`shard-i.decls` (tools/HeavyDecls.lean of these modules: the export roots) and the export file,
and `scripts/check_export_scope.py` accepted each export with its own `shard-i.decls`:
- the shard ids in the directory are exactly the planned ids (the kernel matrix);
- each `shard-i.modules` is the planned module list of shard i;
- the union of the shard module lists is the full heavy module list;
- the union of the shard root lists contains the full HeavyDecls list of all heavy modules.
So no heavy module and no heavy constant can drop out of the paranoid run. The union can hold
more roots than the full list: a realized constant (`f.eq_1`) belongs to the first module in
import order that realized it, so in a shard import a heavy module can own a constant that a
default-target module owns in the full import. The script prints these extra roots; they are
checked in addition.

Usage (from the repository root):
  scripts/heavy_shards.py ids                      JSON array of the shard ids (kernel matrix)
  scripts/heavy_shards.py plan                     one line per shard: `<id> <cost s> <modules...>`
  scripts/heavy_shards.py modules <id>             the modules of shard <id>, one per line
  scripts/heavy_shards.py check <heavy-modules.txt> <heavy-decls.txt> <dir> <ids-json>
"""

from __future__ import annotations

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import heavy_closure as hc  # noqa: E402

COUNT = 5
ISOLATED = [
    "CatsEffectInLean.Proofs.Phase8.ACSeqSpec",
    "CatsEffectInLean.Proofs.Phase7.MapRefWitness",
]
DEFAULT_WEIGHT = 120
WEIGHTS = Path(__file__).resolve().parent / "heavy_weights.json"


def heavy_modules(errors: list[str]) -> tuple[list[str], list[str]]:
    roots = hc.lakefile_roots()
    if not roots:
        errors.append("no roots for HeavyProofs in lakefile.lean")
    default = set(hc.closure([hc.PROJECT], errors))
    heavy = [m for m in hc.closure(roots, errors) if m not in default]
    return roots, heavy


def plan(errors: list[str]) -> list[list[str]]:
    roots, heavy = heavy_modules(errors)
    hset = set(heavy)
    weights: dict[str, int] = json.loads(WEIGHTS.read_text())
    cl = {r: [m for m in hc.closure([r], errors) if m in hset] for r in roots}
    # units: union-find over roots, joined when one root's closure holds another root
    parent = {r: r for r in roots}

    def find(r: str) -> str:
        while parent[r] != r:
            r = parent[r]
        return r

    for a in roots:
        for b in roots:
            if a != b and b in cl[a]:
                parent[find(b)] = find(a)
    units: dict[str, set[str]] = {}
    for r in roots:
        units.setdefault(find(r), set()).update(cl[r])

    def cost(ms: set[str]) -> int:
        return sum(weights.get(m, DEFAULT_WEIGHT) for m in ms)

    shards: list[set[str]] = []
    for r in ISOLATED:
        if r not in parent:
            errors.append(f"ISOLATED root {r} is not a HeavyProofs root")
            continue
        shards.append(set(units.pop(find(r), set())))
    order = sorted(units, key=lambda u: (-cost(units[u]), u))
    k = len(shards)
    shards += [set() for _ in range(COUNT)]
    for u in order:
        best = min(range(k, k + COUNT), key=lambda i: (cost(shards[i] | units[u]), i))
        shards[best] |= units[u]
    covered = set().union(*shards)
    if covered != hset:
        errors.append(f"shards do not cover the heavy modules: missing {sorted(hset - covered)[:5]}, "
                      f"extra {sorted(covered - hset)[:5]}")
    if any(not s for s in shards):
        errors.append(f"an empty shard: there are fewer units ({len(units)}) than shards ({COUNT})"
                      " or an ISOLATED root is the same unit as an earlier one")
    # imports first, as in the full list
    return [[m for m in heavy if m in s] for s in shards]


def read_lines(p: Path) -> list[str]:
    return [l.strip() for l in p.read_text().splitlines() if l.strip()]


def check(args: list[str], errors: list[str]) -> None:
    if len(args) != 4:
        errors.append("check needs <heavy-modules.txt> <heavy-decls.txt> <dir> <ids-json>")
        return
    mods_file, decls_file, d, ids_json = Path(args[0]), Path(args[1]), Path(args[2]), args[3]
    shards = plan(errors)
    ids = json.loads(ids_json)
    if ids != list(range(len(shards))):
        errors.append(f"planned ids {ids} differ from the shard ids {list(range(len(shards)))}")
    found = sorted(int(p.name[len("shard-"):-len(".modules")]) for p in d.glob("shard-*.modules"))
    if found != list(range(len(shards))):
        errors.append(f"shard files {found} differ from the shard ids {list(range(len(shards)))}")
    all_mods = read_lines(mods_file)
    all_decls = read_lines(decls_file)
    if not all_mods or not all_decls:
        errors.append("empty full module or constant list")
    if errors:
        return
    if set(all_mods) != set(sum(shards, [])):
        errors.append("the full heavy module list differs from the planned union (wrong checkout?)")
    union_mods: set[str] = set()
    union_decls: set[str] = set()
    for i, planned in enumerate(shards):
        mods = read_lines(d / f"shard-{i}.modules")
        decls = read_lines(d / f"shard-{i}.decls")
        if mods != planned:
            errors.append(f"shard {i}: module list differs from the plan")
        if not decls:
            errors.append(f"shard {i}: no export roots")
        union_mods |= set(mods)
        union_decls |= set(decls)
        print(f"shard {i}: {len(mods)} modules, {len(decls)} export roots")
    if union_mods != set(all_mods):
        errors.append(f"module union differs from the full list: missing {sorted(set(all_mods) - union_mods)[:5]}, "
                      f"extra {sorted(union_mods - set(all_mods))[:5]}")
    missing = sorted(set(all_decls) - union_decls)
    if missing:
        errors.append(f"root union lacks {len(missing)} HeavyDecls constants: {missing[:5]}")
    # A shard root that the full list lacks is checked in addition, not dropped: a realized
    # constant (for example `f.eq_1`) belongs to the first module in import order that realized
    # it. The full import also holds a default-target module that realized it first; the shard
    # import does not, so there a heavy module owns it (run 49538334680: two `ofId?.eq_1`).
    for e in sorted(union_decls - set(all_decls)):
        print(f"extra root (owned by a default-target module in the full import): {e}")
    print(f"union: {len(union_mods)} of {len(all_mods)} modules, {len(union_decls)} of {len(all_decls)} constants")


def main() -> int:
    args = sys.argv[1:]
    errors: list[str] = []
    cmd = args[0] if args else ""
    if cmd == "ids":
        shards = plan(errors)
        out = json.dumps(list(range(len(shards))))
    elif cmd == "plan":
        shards = plan(errors)
        weights = json.loads(WEIGHTS.read_text())
        out = "\n".join(f"{i} {sum(weights.get(m, DEFAULT_WEIGHT) for m in s)} {' '.join(s)}"
                        for i, s in enumerate(shards))
    elif cmd == "modules" and len(args) == 2 and args[1].isdigit():
        shards = plan(errors)
        i = int(args[1])
        if i >= len(shards):
            errors.append(f"no shard {i}")
        out = "\n".join(shards[i]) if i < len(shards) else ""
    elif cmd == "check":
        check(args[1:], errors)
        out = "" if errors else "OK: the shards cover every heavy module and every heavy constant"
    else:
        print(__doc__, file=sys.stderr)
        return 2
    if errors:
        for e in errors:
            print(f"FAIL: {e}", file=sys.stderr)
        return 1
    print(out)
    return 0


if __name__ == "__main__":
    sys.exit(main())
