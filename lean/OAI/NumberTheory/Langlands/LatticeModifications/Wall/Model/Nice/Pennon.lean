module
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Pennon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Cloth
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.AirClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.LinkClosure

/-! Closure: deployed vertical lines. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model
open AG

attribute [local instance]
  chartDim landAPI Crewed.airAPI Crewed.linkAPI

public theorem Nice.pennon
    {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S} {N : Precision S}
    {M : Model O T} (h : M.Nice) {m : ℕ} (s : M.Slack N m) (L : VLine M.param) :
    Nonempty (Pennon s.toFlex L) := by
  exact s.pennon h L

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model
