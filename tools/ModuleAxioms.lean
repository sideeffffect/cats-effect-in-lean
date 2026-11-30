import Lean

/-! Axiom check of every constant declared in the given modules (track P7D, decision 69). The
default target gets this from `lake check` (sandboxed build, export, kernel replay, axiom check)
and the lean-action axiom audit; a module of a heavy library (`HeavyProofs`, `TwinChecks`) gets it
here, in `scripts/check_heavy_module.sh`. Allowed axioms: `propext`, `Classical.choice`,
`Quot.sound`. Prints the counts; exit 1 on another axiom or on no constant.
Run (after the modules are built): `lake env lean --run tools/ModuleAxioms.lean <module>...` -/

open Lean

instance : MonadEnv (StateT Environment IO) where
  getEnv := get
  modifyEnv f := modify f

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: ModuleAxioms <module>..."
    return 2
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  let env ← importModules (mods.toArray.map ({ module := · })) {}
  let mut n := 0
  let mut bad := 0
  for (c, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? c then
      if mods.contains (env.header.moduleNames[idx.toNat]!) then
        n := n + 1
        let (axs, _) ← (collectAxioms c : StateT Environment IO (Array Name)).run env
        for a in axs do
          unless allowed.contains a do
            IO.println s!"FAIL: {c} uses axiom {a}"
            bad := bad + 1
  IO.println s!"module axioms: {n} constants in {mods.length} module(s); {bad} forbidden axiom use(s)"
  return if bad == 0 && n > 0 then 0 else 1
