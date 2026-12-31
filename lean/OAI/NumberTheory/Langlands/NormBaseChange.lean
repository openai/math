module

public import OAI.NumberTheory.Langlands.NormModulus
public import OAI.NumberTheory.Langlands.Idele.ArchScalar
public import OAI.NumberTheory.Langlands.RingHom.ExplicitNorm

/-!
# Further identities under base change
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

open Langlands

variable {K : Type} [Field K] [NumberField K]

variable {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]

private theorem fin (f : K →+* L) : f.Finite := by
  let := f.toAlgebra
  exact (inferInstance : Module.Finite K L)

section Galois

variable {f : K →+* L} [Fintype f.Gal]

theorem Adele.map_norm_gal (hf : f.IsGalois) (x : Adele L) :
    map f (norm f x) = ∏ σ : f.Gal, map σ.toRingHom x :=
  map_norm_of_prod f f (fun σ : f.Gal => σ.toRingHom)
    (RingHom.algebraNorm_gal hf (fin f)) x

theorem Idele.map_norm_gal (hf : f.IsGalois) (x : Idele L) :
    map f (norm f x) = ∏ σ : f.Gal, map σ.toRingHom x :=
  map_norm_of_prod f f (fun σ : f.Gal => σ.toRingHom)
    (RingHom.algebraNorm_gal hf (fin f)) x

theorem IdeleClass.map_norm_gal (hf : f.IsGalois) (x : IdeleClass L) :
    map f (norm f x) = ∏ σ : f.Gal, map σ.toRingHom x :=
  map_norm_of_prod f f (fun σ : f.Gal => σ.toRingHom)
    (RingHom.algebraNorm_gal hf (fin f)) x

end Galois

section Embeddings

variable (f : K →+* L) {g : K →+* M}
  [Fintype {σ : L →+* M // σ.comp f = g}]
  (hg : g.IsGalois) (h : ∃ j : L →+* M, j.comp f = g)

include hg h

theorem map_algebraNorm_emb (x : L) :
    g (f.algebraNorm x) = ∏ σ : {σ : L →+* M // σ.comp f = g}, σ.val x := by
  apply RingHom.algebraNorm_emb g (fin f)
    Subtype.val Subtype.val_injective (fun σ : {σ : L →+* M // σ.comp f = g} => σ.property)
  obtain ⟨j, hj⟩ := h
  rw [← Nat.card_eq_fintype_card]
  exact hg.card_emb f j hj (fin g)

theorem Adele.map_norm_emb (x : Adele L) :
    map g (norm f x) = ∏ σ : {σ : L →+* M // σ.comp f = g}, map σ.val x :=
  map_norm_of_prod f g Subtype.val (map_algebraNorm_emb f hg h) x

theorem Idele.map_norm_emb (x : Idele L) :
    map g (norm f x) = ∏ σ : {σ : L →+* M // σ.comp f = g}, map σ.val x :=
  map_norm_of_prod f g Subtype.val (map_algebraNorm_emb f hg h) x

theorem IdeleClass.map_norm_emb (x : IdeleClass L) :
    map g (norm f x) = ∏ σ : {σ : L →+* M // σ.comp f = g}, map σ.val x :=
  map_norm_of_prod f g Subtype.val (map_algebraNorm_emb f hg h) x

end Embeddings

variable (f : K →+* L)

namespace Idele

theorem norm_archScalar (x : ℝ≥0ˣ) :
    norm f (archScalar L x) = archScalar K (x ^ f.degree) := by
  rw [← map_archScalar f, norm_map, map_pow]

private theorem split_mod_arch (x : ℝ≥0ˣ) :
    split K (modulus K (archScalar K x)) = archScalar K x := by
  rw [modulus_archScalar, ← archScalar_eq_split]

theorem map_split (x : ℝ≥0ˣ) :
    map f (split K x) = split L (x ^ f.degree) := by
  have : x ^ f.degree = modulus L (map f (split K x)) := by
    rw [modulus_map, modulus_split]
  rw [this, split_apply', map_archScalar, split_mod_arch]

theorem norm_split (x : ℝ≥0ˣ) :
    norm f (split L x) = split K x := by
  calc
    _ = split K (modulus K (norm f (split L x))) := by
        rw [split_apply', norm_archScalar, split_mod_arch]
    _ = _ := by rw [modulus_norm, modulus_split]

end Idele

namespace IdeleClass

theorem map_archScalar (x : ℝ≥0ˣ) :
    map f (archScalar K x) = archScalar L x := by
  rw [← mk_archScalar, map_mk, Idele.map_archScalar, mk_archScalar]

theorem norm_archScalar (x : ℝ≥0ˣ) :
    norm f (archScalar L x) = archScalar K (x ^ f.degree) := by
  rw [← mk_archScalar, norm_mk, Idele.norm_archScalar, mk_archScalar]

theorem map_split (x : ℝ≥0ˣ) :
    map f (split K x) = split L (x ^ f.degree) := by
  rw [← mk_split, map_mk, Idele.map_split, mk_split]

theorem norm_split (x : ℝ≥0ˣ) :
    norm f (split L x) = split K x := by
  rw [← mk_split, norm_mk, Idele.norm_split, mk_split]

end IdeleClass
end OAI.NumberTheory.Langlands
