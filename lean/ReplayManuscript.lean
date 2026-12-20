import Lean
import Lean.Replay

/-! # Recheck project declarations in a fresh Lean kernel environment

Run `lake env lean --run ReplayManuscript.lean` after `lake build Manuscript`. This script is
separate from the proof. The base environment imports the project's external
dependencies, then Lean checks the declarations in Manuscript and the shared local modules it imports.
-/

open Lean

/-- Inspect the actual theorem dependencies, including proofs, using the
same transitive traversal as Lean's `#print axioms`. -/
def checkRoute (env : Environment) : IO Unit := do
  for m in [`Sun518, `Sun518.Bridge, `Sun518.Flux, `Sun518.Control, `Sun518.Rectangle,
            `Sun518.Stencil, `Sun518.Project, `Sun518.Frames, `Sun518.GramAux] do
    if env.header.moduleNames.contains m then
      throw <| IO.userError s!"Unexpected import {m}"
  let checkpoints := [
    `Sun518.beta_integral, `Sun518.MS.radial_U, `Sun518.MS.radial_substitution,
    `Sun518.MS.F_op, `Sun518.MS.green, `Sun518.MS.pull_op,
    `Sun518.MS.R_green, `Sun518.MS.triangle_deriv, `Sun518.MS.energy_deriv,
    `Sun518.MS.energy_cont, `Sun518.MS.energy_top, `Sun518.MS.triangle_integral,
    `Sun518.MS.triangle_identity, `Sun518.MS.tail_integrable,
    `Sun518.MS.gauss_moment, `Sun518.MS.psi_sixths, `Sun518.MS.phi_asym,
    `Sun518.MS.phi_asym_jet, `Sun518.MS.pair_phi, `Sun518.MS.upper_from_limit, `Sun518.MS.phi_lower,
    `Sun518.MS.match_pair, `Sun518.MS.edge_value, `Sun518.MS.boundary_expansion,
    `Sun518.MS.tc_hom, `Sun518.MS.tc_asym, `Sun518.MS.hom_unique, `Sun518.MS.fixed_local,
    `Sun518.MS.uniform_first, `Sun518.MS.uniform_second, `Sun518.MS.correction_expansion,
    `Sun518.MS.mellin_recurrence, `Sun518.MS.mellin_asymptotic, `Sun518.MS.a_stirling,
    `Sun518.MS.delta_zero, `Sun518.MS.mellin, `Sun518.MS.reduction,
    `Sun518.MS.logJ_series, `Sun518.MS.extract]
  let (_, deps) := ((CollectAxioms.collect `Sun518.MS.sun_conjecture_5_18).run env).run {}
  let missing := checkpoints.filter fun n => !deps.visited.contains n
  unless missing.isEmpty do
    throw <| IO.userError s!"Missing dependencies {missing}"
  for n in [`Sun518.R_deriv, `Sun518.tri_deriv, `Sun518.expansion_of_flux,
            `Sun518.sun_conjecture_5_18] do
    if deps.visited.contains n then
      throw <| IO.userError s!"Unexpected dependency {n}"
  for a in deps.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throw <| IO.userError s!"Unexpected axiom {a}"
  IO.println s!"Verified {checkpoints.length} manuscript dependencies. Axioms: {deps.axioms}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let isLocal := fun (m : Name) => (`Manuscript).isPrefixOf m || (`Sun518).isPrefixOf m || (`Sun524).isPrefixOf m
  let env ← importModules #[{ module := `Manuscript }] {}
  checkRoute env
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
  for n in [`Sun518.MS.sun_conjecture_5_18, `Sun518.MS.main_expansion, `Sun518.absolute_convergence,
            `Sun518.MS.harmonic_identity, `Sun518.MS.zeta3_eq, `Sun518.MS.fifth_sum] do
    unless verified.toKernelEnv.find? n matches some (.thmInfo _) do
      throw <| IO.userError s!"Missing theorem {n}"
  IO.println s!"Kernel replay succeeded for {total} declarations from {count} modules."
