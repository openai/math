module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac.Dress
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.WildResult
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.API
public import OAI.NumberTheory.Langlands.WeightMonodromy.PackLaw
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Arena.Assembly
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage.Clear
import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac.Admits

/-!
# Jordan two-scale incidence from restriction and sparse incidence

Intermediate closure. See `LabelClosure` for final discharge.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label

public theorem through [Sparse.PackingAPI] (w : Restr.WildRestrictionThm)
    (s : Sparse.Theorem) (p : Almanac.LeftOk) :
    Admits PanelPermit := by
  exact Almanac.admits (Voyage.breeze Arena.assembly) w s p

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label
