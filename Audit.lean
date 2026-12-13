import Lean
import Lean.Replay
import Lean.Util.CollectAxioms

/-!
Run with `lake env lean --run Audit.lean` after `lake build`.
Read the project declarations as data, import only their external prerequisites
and ask Lean's own kernel to replay the project. This is not a second kernel.
-/
open Lean

private def targets : Array Name := #[
  `SatRank.CNF.size, `SatRank.CNF.distinct, `SatRank.CNF.input_sign,
  `SatRank.CNF.fixed_template, `SatRank.CNF.satisfiable_iff,
  `SatRank.Term.degree_eq, `SatRank.integral_bound, `SatRank.main_bound,
  `SatRank.edge_bound, `SatRank.many_terms, `SatRank.one_term_lower,
  `SatRank.one_term_sharp, `SatRank.some_many_reads, `SatRank.overlap, `SatRank.nine_switches,
  `SatRank.polynomial_root, `SatRank.square_reads, `SatRank.wide_pairs_and_reads]

private def deps (env : Environment) (n : Name) : Array Name :=
  let (_, state) := ((CollectAxioms.collect n).run env).run {}
  state.axioms

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut todo : List Name := [`Overlap]
  let mut visited : NameSet := {}
  let mut external : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  let mut proofs := 0
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail
    if visited.contains name then continue
    visited := visited.insert name
    if name.getRoot != `Overlap then
      external := external.push { module := name }
      continue
    let (data, _) ← readModuleData (← findOLean name)
    if data.isModule then
      throw <| IO.userError s!"unexpected split module data for {name}"
    modules := modules + 1
    for imp in data.imports do
      todo := imp.module :: todo
    for c in data.constants do
      if c.isUnsafe || c.isPartial then
        throw <| IO.userError s!"would skip declaration {c.name}"
      if let .axiomInfo _ := c then
        throw <| IO.userError s!"project axiom {c.name}"
      if let .thmInfo _ := c then proofs := proofs + 1
      if decls.contains c.name then
        throw <| IO.userError s!"duplicate project declaration {c.name}"
      decls := decls.insert c.name c
  let base ← importModules external {} (trustLevel := 0)
  for (name, _) in decls do
    if base.contains name then
      throw <| IO.userError s!"project declaration already imported: {name}"
  let env ← Environment.replay decls base
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in targets do
    unless decls.contains n && env.contains n do
      throw <| IO.userError s!"missing target {n}"
    let axs := deps env n
    IO.println s!"{n}: {axs}"
    for ax in axs do
      unless allowed.contains ax do
        throw <| IO.userError s!"unexpected dependency {ax} of {n}"
  let (_, allDeps) := ((do
    for (n, _) in decls do
      CollectAxioms.collect n : CollectAxioms.M Unit).run env).run {}
  for ax in allDeps.axioms do
    unless allowed.contains ax do throw <| IO.userError s!"unexpected axiom {ax}"
  IO.println s!"Lean {Lean.versionString}: {modules} project modules, {decls.size} declarations ({proofs} theorem declarations)."
  IO.println s!"PASS: kernel replay, {targets.size} named checks, all project dependencies within {allowed}."
