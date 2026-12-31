module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SmokeAPI.Smoke
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SmokeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesCrossClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PlazaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureAngle
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ArenaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.AG.ConstructibleClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open scoped AG.Concrete Concrete

public theorem smokeAPI (R : Roster) : SmokeAPI R := by
  have := angleLawTheorem R
  have := AG.fiberDimAPI
  exact smokeProof R (fun _ => inferInstance)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
