import Lean
import Lean.Replay

/-! # Recheck project declarations in a fresh Lean kernel environment

Run `lake env lean --run Replay518.lean` after `lake build`. This script is
separate from the proof. The base environment imports the project's external
dependencies, then Lean checks the declarations from all Sun518 modules and the local Sun524 modules that they import.
-/

open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let isLocal := fun (m : Name) => (`Sun518).isPrefixOf m || (`Sun524).isPrefixOf m
  let env ← importModules #[{ module := `Sun518 }] {}
  let mut externals : Array Import := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if isLocal mod then
      for dep in data.imports do
        if !isLocal dep.module then
          externals := externals.push dep
  let base ← importModules externals {}
  for mod in base.header.moduleNames do
    if isLocal mod then
      throw <| IO.userError s!"Unexpected project import {mod}"
  let mut verified := base
  let mut count := 0
  let mut total := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if isLocal mod then
      count := count + 1
      let mut decls : Std.HashMap Name ConstantInfo := {}
      for c in data.constants do
        if c matches .axiomInfo _ then
          throw <| IO.userError s!"Unexpected axiom {c.name}"
        -- Lean generates a separate compiler implementation of recursive
        -- definitions. It is not part of the logical definition.
        if (c.isUnsafe || c.isPartial) && c.name.toString.endsWith "._unsafe_rec" then
          IO.println s!"Skipping compiler auxiliary {c.name}"
          continue
        if c.isUnsafe || c.isPartial then
          throw <| IO.userError s!"Unexpected unsafe or partial declaration {c.name}"
        -- Independent imports can generate the same equation theorem.
        -- Use the same equality test for theorem types as Lean's importer.
        if let some old := verified.toKernelEnv.find? c.name then
          match old, c with
          | .thmInfo a, .thmInfo b =>
            if a.type == b.type && a.levelParams == b.levelParams && a.all == b.all then
              continue
          | _, _ => pure ()
          throw <| IO.userError s!"Conflicting declaration {c.name}"
        decls := decls.insert c.name c
      -- Distinct modules can have private names with identical short forms.
      -- Keep the kernel environment across modules, resetting elaborator state.
      let checked ← verified.replay decls
      verified := Environment.ofKernelEnv checked.toKernelEnv
      for (n, _) in decls do
        unless (verified.toKernelEnv.find? n).isSome do
          throw <| IO.userError s!"Missing replayed declaration {n}"
      total := total + decls.size
  for n in [`Sun518.sun_conjecture_5_18, `Sun518.main_expansion, `Sun518.absolute_convergence,
            `Sun518.harmonic_identity, `Sun518.zeta3_eq, `Sun518.fifth_sum] do
    unless verified.toKernelEnv.find? n matches some (.thmInfo _) do
      throw <| IO.userError s!"Missing theorem {n}"
  IO.println s!"Kernel replay succeeded for {total} declarations from {count} modules."
