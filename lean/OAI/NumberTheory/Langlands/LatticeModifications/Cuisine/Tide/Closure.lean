module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Solver
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.SolverProof
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RidgeClosure

/-!
# Movement solver closure, given Coast
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

theorem solver [Serre.Available.{0}] [Coast] : Solver := by
  have : Line := line
  exact solver_of_line

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
