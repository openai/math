module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.Ward
public import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.PriceCuts

/-! The ward is closed under cuts. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
open CategoryTheory DG

variable {C : DGCat.{0}} [Stable C] {m : Mark C} {P : Price C.triCat}

theorem Ward.upper (d : P.Display P m.h) {X} (w : m.Ward X) (p) :
    m.Ward (P.upper p X) := by
  have : IsIso (m.arrow X) := w
  obtain ⟨i,j,t⟩ := (P.cut p X).ext
  have h := (P.cut p X).high
  have l := (P.cut p X).low
  obtain ⟨k,e⟩ := P.lift t l (d.high h) (m.h.map i ≫ inv (m.arrow X))
  replace l := P.low_mono l (show p ≤ p+1 by simp)
  refine ⟨k, P.lift_ext t l h ?_, P.lift_ext (d.exact t) (d.low l) (d.high h) ?_⟩
  · rw [Category.assoc,e,← Category.assoc,← m.naturality]
    simp
  · rw [Category.assoc,← m.naturality,← Category.assoc,e]
    simp

theorem restricts (d : P.Display P m.h) :
    P.Restricts (C := (C.full m.Ward).triCat) (C.ι m.Ward).h := by
  have a : (C.ι m.Ward).QFF := C.reindex_qff _
  have := a.full
  have := a.faithful
  apply Price.restricts_of_upper (C.ι m.Ward).exact
  exact fun p X => ⟨⟨_, X.property.upper d p⟩, ⟨Iso.refl _⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
