module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Tax
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Braid.Cord

/-! The stable ideal in the ribbon family. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily

open AG Space

set_option backward.isDefEq.respectTransparency.types false in
public theorem taxes {R : Roster} (S : Shape R) : Taxes S := by
  refine Filter.Eventually.of_forall fun l Z h => ?_
  have spot (x : Strip S l R.home) : Axle.spot (R := R) x = point x ⊥ := by
    simp [Axle.spot, bpt, basePt]
  obtain ⟨I,fg,v,s⟩ := Braid.tariff (Oplus S l) (stain S l) (by intros; rfl)
    Z h.closed (fun x a ha => by simpa only [spot] using! h.stable x.1 x.2 a ha)
  exact ⟨I,fg,v,fun x e a ha => s x e _ a ha _ rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily
