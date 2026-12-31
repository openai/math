module

public import OAI.NumberTheory.Langlands.CompleteDef
public import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Arrow costs
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory

namespace TriCat

variable (C : TriCat) {X Y Z : C}

lemma coneObj_ext (f : X ⟶ Y) : C.ext X Y (C.coneObj f) :=
  (C.coneObj_tri f).choose_spec.ext

lemma coneObj_oct (f : X ⟶ Y) (g : Y ⟶ Z) :
    C.ext (C.coneObj f) (C.coneObj (f ≫ g)) (C.coneObj g) :=
  (C.coneObj_tri f).choose_spec.oct_ext (C.coneObj_tri g).choose_spec
    (C.coneObj_tri (f ≫ g)).choose_spec

lemma Exact.coneObj {C} {X Y : (C : TriCat)} {E : TriCat} {F : C ⥤ E}
    (h : Exact F) (f : X ⟶ Y) :
    Nonempty (E.coneObj (F.map f) ≅ F.obj (C.coneObj f)) := by
  obtain ⟨g,t⟩ := C.coneObj_tri f
  obtain ⟨_,k⟩ := E.coneObj_tri (F.map f)
  exact ⟨(k.cone_iso (h t)).choose⟩

end TriCat

namespace Price

variable {C : TriCat.{0}} (P : Price C) {X Y B : C} {f : X ⟶ Y} {g : Y ⟶ B}

lemma cost_nonneg (f : X ⟶ Y) : 0 ≤ P.cost f :=
  P.mass_nonneg _

lemma cost_eq (t : C.tri f g) : P.cost f = P.mass B :=
  P.mass_iso ((C.coneObj_tri f).choose_spec.cone_iso t).choose

lemma cost_eq' (t : C.tri f g) : P.cost g = P.mass X := by
  obtain ⟨_,s⟩ := C.exists_susp X
  obtain ⟨_,k⟩ := t.rot s
  rw [P.cost_eq k, P.mass_susp s]

lemma cost_eq_zero_iff : P.cost f = 0 ↔ IsIso f := by
  obtain ⟨_,t⟩ := C.coneObj_tri f
  rw [P.cost_eq t, P.mass_eq_zero_iff, t.iso₁_iff]

lemma cost_isIso (f : X ⟶ Y) [IsIso f] : P.cost f = 0 := P.cost_eq_zero_iff.mpr ‹_›

@[simp] lemma cost_id (X : C) : P.cost (𝟙 X) = 0 := P.cost_isIso _

lemma abs_mass_sub_le_cost (f : X ⟶ Y) : |P.mass Y - P.mass X| ≤ P.cost f :=
  P.abs_mass_sub_left (C.coneObj_ext f)

lemma abs_r_sub_le_cost (p : ℝ) (f : X ⟶ Y) : |P.r p Y - P.r p X| ≤ P.cost f :=
  P.abs_r_sub_left p (C.coneObj_ext f)

lemma norm_Z_sub_le_cost (f : X ⟶ Y) : ‖P.Z Y - P.Z X‖ ≤ P.cost f := by
  rw [P.add (C.coneObj_ext f), add_sub_cancel_left]
  exact P.norm_Z_le_mass _

variable (f g)

lemma cost_comp_le : P.cost (f ≫ g) ≤ P.cost f + P.cost g :=
  P.mass_triangle (C.coneObj_oct f g)

lemma cost_left_le : P.cost f ≤ P.cost (f ≫ g) + P.cost g :=
  P.mass_triangle_left (C.coneObj_oct f g)

lemma cost_right_le : P.cost g ≤ P.cost f + P.cost (f ≫ g) :=
  P.mass_triangle_right (C.coneObj_oct f g)

lemma cost_comp_iso [IsIso g] : P.cost (f ≫ g) = P.cost f :=
  le_antisymm (by simpa [P.cost_isIso g] using P.cost_comp_le f g)
    (by simpa [P.cost_isIso g] using P.cost_left_le f g)

lemma cost_iso_comp [IsIso f] : P.cost (f ≫ g) = P.cost g :=
  le_antisymm (by simpa [P.cost_isIso f] using P.cost_comp_le f g)
    (by simpa [P.cost_isIso f] using P.cost_right_le f g)

end Price
end OAI.NumberTheory.Langlands
