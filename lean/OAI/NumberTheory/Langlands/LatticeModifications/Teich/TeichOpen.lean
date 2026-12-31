module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teich
public import OAI.NumberTheory.Langlands.AG.SchemeDefs
import OAI.NumberTheory.Langlands.AG.SpaceBase
import OAI.NumberTheory.Langlands.AG.SpaceScheme
import OAI.NumberTheory.Langlands.AG.AffSpace.Affine
import OAI.NumberTheory.Langlands.AG.Invert

/-! # Teich chart as open -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Teich
open AG Space

variable (k : Type) [CommRing k] (n : ℕ) (E : Type) (l : ℕ)

private lemma ambient (ι : Type) : IsAffine (AffSpace (pt k) ι) := by
  let i := ptIso k
  let j : AffSpace (Spec (baseAlg k)) ι ≅ AffSpace (pt k) ι :=
    ⟨AffSpace.map i.inv _, AffSpace.map i.hom _, by
      rw [← AffSpace.map_comp, Iso.inv_hom_id, AffSpace.map_id], by
      rw [← AffSpace.map_comp, Iso.hom_inv_id, AffSpace.map_id]⟩
  exact ⟨_, ⟨asIso (AffSpace.ofSpec _ _) ≪≫ j⟩⟩

section
variable {k n E l} {A B : CommAlgCat.{0} k}

private def det (x : AffSpace (pt k) (Index n E l) A) (e : E) : A :=
  (matrix x.2 e).det

private lemma det_map (φ : A ⟶ B) (x : AffSpace (pt k) (Index n E l) A) (e : E) :
    det ((AffSpace ..).map φ x) e = φ (det x e) := by
  change (matrix (φ.hom.toRingHom ∘ x.2) e).det = _
  rw [matrix_map, ← RingHom.map_det]; rfl


private lemma det_range (x : AffSpace (pt k) (Index n E l) A) :
    x ∈ Set.range (openSub k n E l).ι.app ↔ ∀ e, IsUnit (det x e) := by
  simp only [det, ← Matrix.isUnit_iff_isUnit_det]
  constructor
  · rintro ⟨y,rfl⟩; exact y.property
  · intro h; exact ⟨⟨x,h⟩,rfl⟩

end

lemma isAffine : IsAffine (basic k n E l) :=
  .of_range_units (openSub k n E l).ι det det_map det_range (ambient ..)

instance : IsScheme (basic k n E l) := (isAffine ..).scheme

lemma openImm [Finite E] : OpenImm (openSub k n E l).ι :=
  .of_range_units_affine _ det det_map det_range (ambient ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Teich
