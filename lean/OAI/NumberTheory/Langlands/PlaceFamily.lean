module

public import OAI.NumberTheory.Langlands.PlacesLocal
public import OAI.NumberTheory.Langlands.GaloisBasic
import OAI.NumberTheory.Langlands.Place.Approximation
import OAI.NumberTheory.Langlands.LocalClosureEmbeddings

/-!
# Local tensor decomposition: flexible version

We allow the dense completion map `K → k` to be given (e.g. the standard
`ℚ → ℚ_[p]`), rather than requiring the opaque choice `v.Comp`. We also
allow reindexings of the product on the right.
-/

public noncomputable section

open scoped TensorProduct
open Module (finrank)

namespace OAI.NumberTheory.Langlands

variable {K L k ι : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [NontriviallyNormedField k] [Algebra K L] [Algebra K k]

/-- A family of places indexing all places compatible with the completion `K → k`.
For the tensor theorem we also ask for the induced `k`-actions on the completions. -/
structure PlaceFamily (K k : Type) [Field K] [Algebra K L]
    [NontriviallyNormedField k] [Algebra K k] (w : ι → Place L) : Prop where
  inj : Function.Injective w
  mem_range {u : Place L}
    (hu : ∀ x : K, u.abv (algebraMap K L x) = ‖algebraMap K k x‖) : u ∈ Set.range w
  dense : DenseRange (algebraMap K k)

namespace PlaceFamily

variable {w : ι → Place L} (h : PlaceFamily K k w)
  [∀ i, NormedAlgebra k (w i).Comp]
  [∀ i, IsScalarTower K k (w i).Comp]

variable [LocalFld k]

private def embFun :
    (Σ i, (w i).Comp →ₐ[k] AlgClosure k) → (L →ₐ[K] AlgClosure k)
  | ⟨i, f⟩ => (f.restrictScalars K).comp (IsScalarTower.toAlgHom K L (w i).Comp)

include h

omit [NumberField K] in
private theorem emb_surj : Function.Surjective (embFun (K := K) (k := k) (w := w)) := by
  intro f
  obtain ⟨u, g, hg, he⟩ := exists_extend_bar f.toRingHom
  obtain ⟨i, rfl⟩ := h.mem_range (u := u) fun x => by
    rw [← u.norm_algebraMap, ← hg.norm_map_of_map_zero (map_zero _), he,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, f.commutes,
      IsScalarTower.algebraMap_apply K k (AlgClosure k), norm_algebraMap'']
  have hc (x : k) : g (algebraMap k _ x) = algebraMap k _ x := by
    refine h.dense.induction_on x (isClosed_eq
      (hg.continuous.comp (isometry_algebraMap _ _).continuous)
      (isometry_algebraMap _ _).continuous) ?_
    intro a
    simp only [← IsScalarTower.algebraMap_apply]
    rw [IsScalarTower.algebraMap_apply K L (w i).Comp, he]
    exact f.commutes a
  exact ⟨⟨i, { g with commutes' := hc }⟩, AlgHom.ext he⟩

private def tensorHom : k ⊗[K] L →ₐ[k] (Π i, (w i).Comp) :=
  Algebra.TensorProduct.lift (Algebra.ofId _ _)
    (IsScalarTower.toAlgHom K L _) (fun _ _ => mul_comm ..)

omit h [NumberField K] [LocalFld k] in
private lemma tensorHom_tmul (x : k) (y : L) :
    tensorHom (w := w) (x ⊗ₜ[K] y) = algebraMap k _ x * algebraMap L _ y := by
  erw [tensorHom, Algebra.TensorProduct.lift_tmul]
  rfl

variable [Finite ι]

private theorem tensor_surj :
    Function.Surjective (tensorHom (K := K) (k := k) (w := w)) := by
  let f := (tensorHom (K := K) (k := k) (w := w)).toLinearMap
  let := Fintype.ofFinite ι
  intro y
  refine (Place.denseRange_pi w h.inj).induction_on y
    f.range.closed_of_finiteDimensional (fun x => ?_)
  exact ⟨1 ⊗ₜ[K] x, (tensorHom_tmul 1 x).trans (by rw [map_one, one_mul])⟩

lemma finrank_pi :
    finrank k (Π i, (w i).Comp) = finrank K L := by
  apply le_antisymm
  · rw [← Module.finrank_baseChange (R := k) (M' := L)]
    exact tensorHom.toLinearMap.finrank_le_finrank_of_surjective h.tensor_surj
  · let := Fintype.ofFinite ι
    have := fun i => LocalFld.finiteDimensional k (w i).Comp
    rw [Module.finrank_pi_fintype]
    simpa only [Fintype.card_sigma, AlgHom.card] using
      Fintype.card_le_of_surjective _ h.emb_surj

omit [Finite ι] in
lemma sum_finrank [Fintype ι] : ∑ i, finrank k (w i).Comp = finrank K L := by
  have := fun i => LocalFld.finiteDimensional k (w i).Comp
  rw [← Module.finrank_pi_fintype, h.finrank_pi]

/-- All embeddings of L over K correspond to embeddings of the completions. -/
def embEquiv : (Σ i, (w i).Comp →ₐ[k] AlgClosure k) ≃ (L →ₐ[K] AlgClosure k) :=
  Equiv.ofBijective embFun (by
    let := Fintype.ofFinite ι
    have := fun i => LocalFld.finiteDimensional k (w i).Comp
    exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨h.emb_surj, by
      simp only [Fintype.card_sigma, AlgHom.card, h.sum_finrank]⟩)

lemma embEquiv_apply (i) (f : (w i).Comp →ₐ[k] AlgClosure k) (x : L) :
    h.embEquiv ⟨i, f⟩ x = f (algebraMap L _ x) := by rfl

/-- The tensor decomposition. -/
def tensorEquiv : k ⊗[K] L ≃ₐ[k] (Π i, (w i).Comp) :=
  AlgEquiv.ofBijective tensorHom (by
    have := fun i => LocalFld.finiteDimensional k (w i).Comp
    refine ⟨?_, h.tensor_surj⟩
    change Function.Injective (tensorHom (K := K) (k := k) (w := w)).toLinearMap
    rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    · exact h.tensor_surj
    · rw [Module.finrank_baseChange, h.finrank_pi])

lemma tensorEquiv_tmul (x : k) (y : L) :
    h.tensorEquiv (x ⊗ₜ[K] y) = algebraMap k _ x * algebraMap L _ y :=
  tensorHom_tmul x y

end PlaceFamily
end OAI.NumberTheory.Langlands
