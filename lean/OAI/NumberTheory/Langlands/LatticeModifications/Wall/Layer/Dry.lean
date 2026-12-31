module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScreen
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer.Desert

/-! Closure: validity and readability of plain layers. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer

public theorem dry {R : Roster} (S : Shape R) (D : Setting R) (m : ℕ) :
    (plain S m).Valid ∧ Nonempty (Reading D (plain S m)) := by
  have := AG.chartDim R.k
  have := AG.chowField R.k R.p
  have := Concrete.courtyard R.k
  exact desert S D m

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Layer
