module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.FlagAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Powers

import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Proof
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureLang
import OAI.NumberTheory.Langlands.AG.Grass.Closure
import OAI.NumberTheory.Langlands.AG.ProperDescentClosure

/-! # Flag and power closure -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Hasse

theorem flagAPI : FlagAPI := by
  have := AG.Grass.api
  have := AG.Concrete.langMatrixAPI
  exact flagProof

theorem powersAPI : PowersAPI := by
  have := AG.Grass.api
  have := flagAPI
  exact powersProof AG.properDescent

end OAI.NumberTheory.Langlands.LatticeModifications.Hasse
