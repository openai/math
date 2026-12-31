module

public import OAI.NumberTheory.Langlands.TriCat.TriAPI
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Biproducts
-/

public section

namespace OAI.NumberTheory.Langlands.TriCat

open CategoryTheory Preadditive Limits

universe u v

variable {C : TriCat.{u}} {D : TriCat.{v}} {X Y : C}

lemma tri.total {b : BinaryBicone X Y} (t : C.tri b.inl b.snd) :
    b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 _ := by
  let f := (b.fst ≫ b.inl + b.snd ≫ b.inr) - 𝟙 b.pt
  obtain ⟨i, h⟩ := t.desc (k := f) (by simp [f, comp_sub, comp_add])
  have e : b.inr ≫ (b.snd ≫ i) = 0 := by rw [h]; simp [f, comp_sub, comp_add]
  have : i = 0 := by simpa using e
  apply sub_eq_zero.mp
  change f = 0
  rw [← h, this, comp_zero]

lemma tri_bicone (X Y : C) : ∃ b : BinaryBicone X Y, C.tri b.inl b.snd := by
  obtain ⟨Z, f, g, r, s, t, hr, hs⟩ := C.split X Y
  refine ⟨⟨Z, r, g, f, s - s ≫ r ≫ f, hr, t.comp, ?_, ?_⟩, t⟩
  · simp [sub_comp, hr]
  · simp [sub_comp, t.comp, hs]

instance : HasBinaryBiproducts C := by
  refine ⟨fun X Y => ?_⟩
  obtain ⟨b, t⟩ := tri_bicone X Y
  exact HasBinaryBiproduct.mk ⟨b, isBinaryBilimitOfTotal b t.total⟩

lemma tri_of_bilimit {b : BinaryBicone X Y} (h : b.IsBilimit) :
    C.tri b.inl b.snd := by
  obtain ⟨a, t⟩ := tri_bicone X Y
  have u : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 _ := by
    refine h.isLimit.hom_ext ?_
    rintro ⟨⟨⟩⟩ <;> simp [add_comp]
  let e : a.pt ≅ b.pt :=
    ⟨a.fst ≫ b.inl + a.snd ≫ b.inr, b.fst ≫ a.inl + b.snd ≫ a.inr,
      by simpa [add_comp, comp_add] using t.total,
      by simpa [add_comp, comp_add] using u⟩
  exact t.of_iso (.refl _) e (.refl _) (by simp [e, comp_add]) (by simp [e, add_comp])

lemma biprod_tri (C : TriCat) (X Y : C) :
    C.tri (biprod.inl : X ⟶ X ⊞ Y) biprod.snd :=
  tri_of_bilimit (BinaryBiproduct.isBilimit X Y)

lemma Exact.additive {F : C ⥤ D} (h : Exact F) : F.Additive := by
  have : F.PreservesZeroMorphisms := ⟨fun _ _ => h.map_zero⟩
  have : PreservesBinaryBiproducts F := by
    refine ⟨fun {X Y} => ⟨fun {b} hb => ⟨isBinaryBilimitOfTotal _ (tri.total ?_)⟩⟩⟩
    exact h (tri_of_bilimit hb)
  exact F.additive_of_preservesBinaryBiproducts

end OAI.NumberTheory.Langlands.TriCat
