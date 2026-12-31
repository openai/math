module

public import OAI.NumberTheory.Langlands.ConeSum
public import OAI.NumberTheory.Langlands.CAT0InnerProductSpaces

/-!
# Barycenters in inner product spaces

Weighted sums are the usual vector sums; barycenters obtained by normalization.
-/

public section

namespace OAI.NumberTheory.Langlands

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {s : Finset ι} {w : ι → ℝ}

lemma isConeWeightedSum_innerProductSpace (hw : ∀ i ∈ s, 0 ≤ w i) (x : ι → E) :
    IsConeWeightedSum s w x (∑ i ∈ s, w i • x i) := by
  have h (p : E) : ∑ i ∈ s, w i * pairing (x i) p = pairing (∑ i ∈ s, w i • x i) p := by
    simp only [pairing_eq_inner, sum_inner, real_inner_smul_left]
  exact ⟨hw, fun p => (h p).le, h _⟩

lemma isGeoMean_innerProductSpace (hw : GeoWeights s w) {x : ι → E} {p : E}
    (he : (∑ i ∈ s, w i) • p = ∑ i ∈ s, w i • x i) :
    IsGeoMean s w x p := by
  have := CAT0Cone.of_innerProductSpace E
  rw [isGeoMean_iff_isConeWeightedSum hw, dilate_eq_smul _ hw.pos.le, he]
  exact isConeWeightedSum_innerProductSpace hw.nonneg x

lemma geoMean_innerProductSpace (hw : GeoWeights s w) (x : ι → E) :
    geoMean s w x = (∑ i ∈ s, w i)⁻¹ • ∑ i ∈ s, w i • x i := by
  symm
  exact (isGeoMean_innerProductSpace hw (smul_inv_smul₀ hw.pos.ne' _)).eq

lemma IsGeoMean.smul_eq_sum {x : ι → E} {p : E} (hp : IsGeoMean s w x p) :
    (∑ i ∈ s, w i) • p = ∑ i ∈ s, w i • x i := by
  rw [hp.eq, geoMean_innerProductSpace hp.weights, smul_inv_smul₀ hp.weights.pos.ne']

lemma IsGeoMean.mul_eq_sum {x : ι → ℝ} {p : ℝ} (hp : IsGeoMean s w x p) :
    (∑ i ∈ s, w i) * p = ∑ i ∈ s, w i * x i :=
  hp.smul_eq_sum

end OAI.NumberTheory.Langlands
