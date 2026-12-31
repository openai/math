import OAI.Geometry.PlaneColoring.Band.Registry
import OAI.Geometry.PlaneColoring.Cover.Ribbon.Schema
import OAI.Geometry.PlaneColoring.PaletteCrossing.Schema
import OAI.Geometry.PlaneColoring.Parity.Circuit.Schema
import OAI.Geometry.PlaneColoring.Pipes.CensusTest.Census
import OAI.Geometry.PlaneColoring.Pipes.Polish
import OAI.Geometry.PlaneColoring.Pipes.Raw
import OAI.Geometry.PlaneColoring.Sixfold.Cut.Registry
import OAI.Geometry.PlaneColoring.Sixfold.TileCatalog
import OAI.Tactic.FiniteModel.Front.Serialize
import OAI.Tactic.SIMD.Reify

/-!
# Finite problems in the plane-coloring proof

This driver exports the rule systems and queries used to generate resolution and
relational-algebra certificates. Each certificate consumer checks its proof terms
against these same declarations.
-/

open Lean Elab Command
open OAI.Tactic

namespace OAI.Geometry.PlaneColoring

private def schemas : Array (String × Name × Name) := #[
  ("palette-crossing", ``PaletteCrossing.Rules, ``PaletteCrossing.Query),
  ("parity", ``Parity.Circuit.Rules, ``Parity.Circuit.Query),
  ("ribbon", ``Cover.Ribbon.Grid.Rules, ``Cover.Ribbon.Grid.Query),
  ("pipe-census", ``Pipes.CensusTest.Rules, ``Pipes.CensusTest.Query),
  ("pipe-squares", ``Pipes.Raw.Rules, ``Pipes.Raw.Query),
  ("ticket-reduction", ``Pipes.Polish.Rules, ``Pipes.Polish.Query),
  ("tiles", ``Sixfold.Wheel.Rules, ``Sixfold.tileQuery)
]

private def relations : Array (String × Name) := #[
  ("band", `OAI.Geometry.PlaneColoring.Band.Registry),
  ("cut", `OAI.Geometry.PlaneColoring.Sixfold.Cut.Schema)
]

/-- Write the finite problems and a list of their file names in the build directory. -/
def exportFiniteProblems (dir : System.FilePath) : CommandElabM Unit := liftTermElabM do
  IO.FS.createDirAll dir
  let write (file : String) (text : String) : IO Unit := do
    let tmp := dir / (file ++ ".tmp")
    IO.FS.writeFile tmp text
    IO.FS.rename tmp (dir / file)
  for (file, rules, query) in schemas do
    let text ← FiniteModel.Front.Serialize.text SIMD.Reify.mkReifier rules query
    write file (text ++ "\n")
  for (file, registry) in relations do
    let spec ← RelationalAlgebra.Front.getMetadata registry
    write file (← spec.export)
  let files := (schemas.map (·.1) ++ relations.map (·.1)).toList
  let manifest := String.join <| files.map fun file => s!"schemas/{file}\n"
  write "../problems.outputs" manifest

end OAI.Geometry.PlaneColoring
