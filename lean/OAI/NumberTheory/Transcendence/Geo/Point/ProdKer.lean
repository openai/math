module

public import OAI.NumberTheory.Transcendence.Geo.Point.ProdProperty
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

/-! # The ideal of a product of closed immersions
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.SFT

open Scheme.IdealSheafData

variable {S : Scheme} {X Y X' Y' : SFT S}

lemma ker_prodMap (f : X ⟶ X') (g : Y ⟶ Y')
    [IsClosedImmersion f.hom] [IsClosedImmersion g.hom] :
    (prodMap f g).hom.ker =
      f.hom.ker.comap (fst _ _).hom ⊔ g.hom.ker.comap (snd _ _).hom := by
  generalize h : (_ ⊔ _ : (X'.prod Y').X.IdealSheafData) = I
  apply le_antisymm
  · have a := IsClosedImmersion.lift_fac f.hom (I.subschemeι ≫ (fst _ _).hom)
      (by rw [Scheme.Hom.ker_comp, le_map_iff_comap_le, ker_subschemeι, ← h]; exact le_sup_left)
    have b := IsClosedImmersion.lift_fac g.hom (I.subschemeι ≫ (snd _ _).hom)
      (by rw [Scheme.Hom.ker_comp, le_map_iff_comap_le, ker_subschemeι, ← h]; exact le_sup_right)
    generalize @IsClosedImmersion.lift .. = i at a
    generalize @IsClosedImmersion.lift .. = j at b
    have w : i ≫ X.π = j ≫ Y.π := by
      rw [← f.over, ← g.over, ← Category.assoc, a, ← Category.assoc j, b]
      simp
    have he : (prod_pb _ _).lift i j w ≫ (prodMap f g).hom = I.subschemeι := by
      apply (prod_pb X' Y').hom_ext <;> simp [a,b]
    exact (Scheme.Hom.le_ker_comp ((prod_pb _ _).lift i j w) _).trans (by rw [he, ker_subschemeι])
  · rw [← h]
    apply sup_le <;> rw [← le_map_iff_comap_le, ← Scheme.Hom.ker_comp]
    · rw [prodMap_fst_hom]
      apply Scheme.Hom.le_ker_comp
    · rw [prodMap_snd_hom]
      apply Scheme.Hom.le_ker_comp

end AlgebraicGeometry.SFT
