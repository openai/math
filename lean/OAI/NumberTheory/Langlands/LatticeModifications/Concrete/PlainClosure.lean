module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Soundings
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.AG.ChartedClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open _root_.CategoryTheory AG Wall

theorem plainValid {R : Roster} (S : Shape R) (l : ℕ) :
    (Layer.plain S l).Valid := by
  have := chowField R.k R.p
  have := chartedAPI R.k
  exact {
    charted := (R.line_pqp.prod (S.atlas_pqp l)).charted
    etale _ _ h := h.etale
    iso := IsoAbove.of_isIso (𝟙 _) _
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
