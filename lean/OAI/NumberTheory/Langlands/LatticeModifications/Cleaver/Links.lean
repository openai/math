module
public import Mathlib.CategoryTheory.Functor.Category

/-! # Squares with vertical isomorphisms -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open CategoryTheory

variable {C D : Type} [SmallCategory C] [SmallCategory D]
variable {x y z x' y' z' : C}

@[expose] def Links (a : x ≅ x') (b : y ≅ y') (f : x ⟶ y) (f' : x' ⟶ y') :=
  f ≫ b.hom = a.hom ≫ f'

namespace Links

variable {a : x ≅ x'} {b : y ≅ y'} {c : z ≅ z'}
variable {f : x ⟶ y} {f' : x' ⟶ y'} {g : y ⟶ z} {g' : y' ⟶ z'}

theorem eqn (h : Links a b f f') : f ≫ b.hom = a.hom ≫ f' := h

theorem refl (f : x ⟶ y) : Links (Iso.refl _) (Iso.refl _) f f := by simp [Links]

theorem symm (h : Links a b f f') : Links a.symm b.symm f' f := by
  simp only [Links, Iso.symm_hom]
  rw [← cancel_mono b.hom, Category.assoc, Category.assoc, h.eqn]
  simp

theorem comp (h : Links a b f f') (k : Links b c g g') :
    Links a c (f ≫ g) (f' ≫ g') := by
  unfold Links
  rw [Category.assoc, k.eqn, ← Category.assoc, h.eqn, Category.assoc]

theorem trans (h : Links a b f f') {u v : C} {i : x' ≅ u} {j : y' ≅ v} {g}
    (k : Links i j f' g) : Links (a ≪≫ i) (b ≪≫ j) f g := by
  simp only [Links,Iso.trans_hom]
  rw [← Category.assoc, h.eqn, Category.assoc, k.eqn, Category.assoc]

theorem map (F : C ⥤ D) (h : Links a b f f') :
    Links (F.mapIso a) (F.mapIso b) (F.map f) (F.map f') := by
  simpa only [Functor.map_comp] using! congrArg F.map h.eqn

theorem into (h : Links a b f f') {f''} (e : f'' = f') :
    Links a b f f'' := e.symm ▸ h

theorem from_eq (h : Links a b f f') {f''} (e : f'' = f) :
    Links a b f'' f' := e.symm ▸ h

end Links
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
