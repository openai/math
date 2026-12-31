module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Treaty
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.NearClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Surface closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

theorem treatyLaw : TreatyLaw := by
  exact cheap

theorem surfaceLaw : SurfaceLaw := by
  exact ⟨fun P _ _ _ h _ a => (hall P h).surf a⟩

theorem paintLaw : PaintLaw := by
  have := treatyLaw
  have := surfaceLaw
  constructor
  · intro _ _ _ _ _ P _ _ _ h
    apply TreatyLaw.easy P h
    obtain ⟨l,t⟩ := h.basic.stock.has_heading
    exact ⟨⟨trivial, fun _ _ => trivial, fun _ _ => trivial⟩, l, t.leading,
      fun _ _ _ _ _ _ => trivial⟩
  · intro _ _ _ _ _ P _ _ _ h _ a
    exact (SurfaceLaw.holds P h a).toPair

end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
