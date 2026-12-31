module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Westerly
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WesterlyProof
import OAI.NumberTheory.Langlands.AG.UltraClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WhippedEnd

/-! # Arc correctness closure -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

theorem westerlyLawTheorem : WesterlyLaw := by
  let := seamLaw
  exact westerlyLaw (fun _ => AG.ultraChartedTheorem _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
