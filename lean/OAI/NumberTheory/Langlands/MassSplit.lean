module

public import OAI.NumberTheory.Langlands.Price.Mass
public import OAI.NumberTheory.Langlands.TriCat.TriBiprod
public import Mathlib.CategoryTheory.Retract

/-!
# Mass adds on biproducts
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory Limits Preadditive

namespace TriCat

variable {C : TriCat} {A X B : C}

/-- A split triangle gives a biproduct. -/
lemma tri.iso_biprod {f : A ⟶ X} {g : X ⟶ B}
    (t : C.tri f g) {r : X ⟶ A} (h : f ≫ r = 𝟙 A) :
    ∃ e : X ≅ A ⊞ B, e.hom = biprod.lift r g := by
  obtain ⟨s, hs⟩ := t.splits ⟨r, h⟩
  let b : BinaryBicone A B :=
    ⟨X, r, g, f, s - s ≫ r ≫ f, h, t.comp,
      by simp [sub_comp, h], by simp [sub_comp, t.comp, hs]⟩
  refine ⟨⟨biprod.lift b.fst b.snd, biprod.desc b.inl b.inr, ?_, ?_⟩, rfl⟩
  · rw [biprod.lift_desc]
    exact t.total (b := b)
  · ext <;> simp

lemma retract_iso_biprod (r : Retract A X) : ∃ B : C, Nonempty (X ≅ A ⊞ B) := by
  obtain ⟨B, g, t⟩ := C.cone r.i
  obtain ⟨e, _⟩ := t.iso_biprod r.retract
  exact ⟨_, ⟨e⟩⟩

end TriCat

variable {C : TriCat.{0}} {p : ℝ} {A B X : C}

lemma Cuts.upper_biprod (P : Cuts C) (p : ℝ) (A B : C) :
    Nonempty (P.upper p (A ⊞ B) ≅ P.upper p A ⊞ P.upper p B) := by
  obtain ⟨hh, lh, f, _, t⟩ := P.cut p (A ⊞ B)
  obtain ⟨ha, la, fa, _, ta⟩ := P.cut p A
  obtain ⟨hb, lb, fb, _, tb⟩ := P.cut p B
  obtain ⟨g, hg⟩ := P.lift ta la hh (f ≫ biprod.fst)
  obtain ⟨h, hk⟩ := P.lift tb lb hh (f ≫ biprod.snd)
  have eq : biprod.lift g h ≫ biprod.map fa fb = f := by
    apply biprod.hom_ext <;> simp [hg, hk]
  have hp := P.high_ext (C.biprod_tri _ _).ext ha hb
  obtain ⟨k, he⟩ := P.lift t lh hp (biprod.map fa fb)
  have le : p ≤ p + 1 := by linarith
  refine ⟨⟨biprod.lift g h, k, ?_, ?_⟩⟩
  · apply P.lift_ext t (P.low_mono lh le) hh
    rw [Category.assoc, he, eq, Category.id_comp]
  · apply biprod.hom_ext
    · apply P.lift_ext ta (P.low_mono la le) hp
      rw [Category.id_comp, Category.assoc k, biprod.lift_fst,
        Category.assoc, hg, ← Category.assoc, he, biprod.map_fst]
    · apply P.lift_ext tb (P.low_mono lb le) hp
      rw [Category.id_comp, Category.assoc k, biprod.lift_snd,
        Category.assoc, hk, ← Category.assoc, he, biprod.map_snd]

namespace Price

variable (P : Price C)

lemma D_biprod (p : ℝ) (A B : C) : P.D p (A ⊞ B) = P.D p A + P.D p B := by
  unfold D
  rw [P.Z_iso (P.upper_biprod p A B).some, P.add (C.biprod_tri _ _).ext, turnIm_add]

lemma r_biprod (p : ℝ) (A B : C) : P.r p (A ⊞ B) = P.r p A + P.r p B := by
  simp only [P.r_eq, P.D_biprod]
  exact add_add_add_comm ..

lemma mass_biprod (A B : C) : P.mass (A ⊞ B) = P.mass A + P.mass B :=
  P.mass_add_of_r_add (fun p => P.r_biprod p A B)

lemma r_le_of_retract (p : ℝ) (r : Retract A X) : P.r p A ≤ P.r p X := by
  obtain ⟨B, ⟨e⟩⟩ := TriCat.retract_iso_biprod r
  rw [P.r_iso _ e, P.r_biprod]
  exact le_add_of_nonneg_right (P.r_nonneg _ _)

lemma mass_le_of_retract (r : Retract A X) : P.mass A ≤ P.mass X :=
  P.mass_le_of_r_le (fun p => P.r_le_of_retract p r)

end Price

end OAI.NumberTheory.Langlands
