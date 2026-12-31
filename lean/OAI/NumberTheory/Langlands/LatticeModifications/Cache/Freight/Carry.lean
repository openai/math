module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube

/-! Isomorphism squares and pegged squares. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

open _root_.CategoryTheory

variable {C : Type*} [Category* C]
variable {x y z x' y' z' x'' y'' : C}

/-- Vertical isos carry arrows. -/
def Carry (i : x ≅ x') (j : y ≅ y') (f : x ⟶ y) (g : x' ⟶ y') : Prop :=
  f ≫ j.hom = i.hom ≫ g

/-- Carry with peg denominator on the left. -/
def Draw (i : x ≅ x') (j : y ≅ y') (f : x ⟶ y) (p : x' ⟶ x') (g : x' ⟶ y') : Prop :=
  IsIso p ∧ p ≫ i.inv ≫ f ≫ j.hom = g

variable {i : x ≅ x'} {j : y ≅ y'} {k : z ≅ z'} {f : x ⟶ y} {g : x' ⟶ y'}
variable {i' : x' ≅ x''} {j' : y' ≅ y''}

namespace Carry

theorem hom (h : Carry i j f g) : f ≫ j.hom = i.hom ≫ g := h

theorem inv (h : Carry i j f g) : i.inv ≫ f = g ≫ j.inv := by
  rw [← cancel_mono j.hom, Category.assoc, h.hom]
  simp

theorem symm (h : Carry i j f g) : Carry i.symm j.symm g f := h.inv.symm

theorem trans {a : x'' ⟶ y''} (h : Carry i j f g) (k : Carry i' j' g a) :
    Carry (i ≪≫ i') (j ≪≫ j') f a := by
  simp only [Carry, Iso.trans_hom, ← Category.assoc, h.hom]
  simp only [Category.assoc, k.hom]

theorem refl (f : x ⟶ y) : Carry (Iso.refl x) (Iso.refl y) f f := by simp [Carry]

theorem comp {a : y ⟶ z} {b : y' ⟶ z'}
    (h : Carry i j f g) (h' : Carry j k a b) : Carry i k (f ≫ a) (g ≫ b) := by
  unfold Carry
  rw [Category.assoc, h'.hom, ← Category.assoc, h.hom, Category.assoc]

theorem rotate {a : x ≅ y} {b : x' ≅ y'}
    (h : Carry i j a.hom b.hom) : Carry a b i.hom j.hom := h.hom.symm

theorem flip {a : x ≅ y} {b : x' ≅ y'}
    (h : Carry i j a.hom b.hom) : Carry j i a.inv b.inv :=
  h.rotate.inv

theorem id (i : x ≅ x') : Carry i i (𝟙 _) (𝟙 _) := by simp [Carry]

theorem draw (h : Carry i j f g) : Draw i j f (𝟙 _) g :=
  ⟨inferInstance, by simp [h.hom]⟩

theorem forward (h : Carry i j f g) (d : IsIso f) : IsIso g := by
  have e : i.inv ≫ f ≫ j.hom = g := by simp [h.hom]
  rw [← e]; infer_instance

theorem iff_iso (h : Carry i j f g) : IsIso f ↔ IsIso g :=
  ⟨h.forward, h.symm.forward⟩

theorem across (i : x ≅ x') (j : y ≅ y') (f : x ⟶ y) :
    Carry i j f (i.inv ≫ f ≫ j.hom) := by simp [Carry]

end Carry

namespace Draw

variable {p : x' ⟶ x'} {p' : x'' ⟶ x''} {g' : x'' ⟶ y''}

theorem peg (h : Draw i j f p g) : IsIso p := h.1

theorem iso_num (h : Draw i j f p g) (k : IsIso f) : IsIso g := by
  have := h.peg
  rw [← h.2]
  infer_instance

theorem id_peg : Draw i j f (𝟙 _) g ↔ Carry i j f g := by
  refine ⟨fun h => ?_, Carry.draw⟩
  rw [← h.2]
  simpa only [Category.id_comp] using Carry.across i j f

theorem pre (h : Draw i' j' g p' g') (k : Carry i j f g) :
    Draw (i ≪≫ i') (j ≪≫ j') f p' g' := by
  refine ⟨h.peg, ?_⟩
  simp only [Iso.trans_inv, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc f, k.hom, Category.assoc, Iso.inv_hom_id_assoc, h.2]

theorem post (h : Draw i j f p g) (u : Carry i' i' p p') (v : Carry i' j' g g') :
    Draw (i ≪≫ i') (j ≪≫ j') f p' g' := by
  refine ⟨u.forward h.peg, ?_⟩
  rw [← cancel_epi i'.hom, ← v.hom, ← Category.assoc, ← u.hom, ← h.2]
  simp

end Draw

theorem Carry.determine {a : x ≅ y} {b : x' ≅ y'} (h : Carry i j a.hom b.hom) :
    a ≪≫ j ≪≫ b.symm = i := by
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, h.hom]
  simp

theorem Carry.left (a : x ≅ y) (b : x' ≅ y') (j : y ≅ y') :
    Carry (a ≪≫ j ≪≫ b.symm) j a.hom b.hom := by simp [Carry]

theorem Carry.right (a : x ≅ y) (b : x' ≅ y') (i : x ≅ x') :
    Carry i (a.symm ≪≫ i ≪≫ b) a.hom b.hom := by simp [Carry]

