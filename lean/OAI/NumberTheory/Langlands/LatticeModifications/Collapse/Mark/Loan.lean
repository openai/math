module

public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
public import OAI.NumberTheory.Langlands.DG.Tri

import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# A loan against a mark
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
open CategoryTheory DG

variable {C : DGCat.{0}} [Stable C]

/-- Y can be used to estimate X at any test which kills the marking arrow. -/
def Loan (m : Mark C) (Y X : C.Obj) : Prop :=
  ∃ (f : Y ⟶ X) (Z : C.Obj) (k : m.obj X ⟶ Z),
    C.triCat.tri f (m.arrow X ≫ k)

namespace Loan

variable {m : Mark C} {Y X : C.Obj}

lemma iso (h : m.Loan Y X) {Y' X' : C.Obj} (a : Y ≅ Y') (b : X ≅ X') :
    m.Loan Y' X' := by
  obtain ⟨f,Z,k,t⟩ := h
  refine ⟨a.inv ≫ f ≫ b.hom, Z, m.h.map b.inv ≫ k, ?_⟩
  exact C.triCat.of_iso' a b (.refl Z) t (by simp) (by simp [← m.naturality_assoc])

lemma map (h : m.Loan Y X) {D : DGCat.{0}} [Stable D]
    (F : C.triCat ⥤ D.triCat) (hf : TriCat.Exact F)
    {n : Mark D} (hu : m.Backs n F) :
    n.Loan (F.obj Y) (F.obj X) := by
  obtain ⟨f,Z,k,t⟩ := h
  obtain ⟨i,e⟩ := hu X
  refine ⟨F.map f, F.obj Z, i.inv ≫ F.map k,?_⟩
  rw [← e,Category.assoc,Iso.hom_inv_id_assoc,← F.map_comp]
  exact hf t


lemma retract (h : m.Loan Y X) {D : TriCat.{0}}
    (F : C.triCat ⥤ D) (hf : TriCat.Exact F)
    (z : F.map (m.arrow X) = 0) :
    ∃ (i : F.obj X ⟶ F.obj Y) (r : F.obj Y ⟶ F.obj X), i ≫ r = 𝟙 _ := by
  obtain ⟨f,Z,k,t⟩ := h
  obtain ⟨i,e⟩ := (hf t).lift (k := 𝟙 _) (by rw [F.map_comp,z]; simp)
  exact ⟨i,F.map f,e⟩

end Loan
end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
