module

public import OAI.NumberTheory.Langlands.Tensor.EuclideanHeight
public import OAI.NumberTheory.Langlands.Tensor.ModularAPI.ModularAPI
public import OAI.NumberTheory.Langlands.Tensor.PoweringAPI
public import OAI.NumberTheory.Langlands.Tensor.Flats
public import OAI.NumberTheory.Langlands.Tensor.SpectrumExtensionAPI
public import OAI.NumberTheory.Langlands.Tensor.MinimalAPI
public import OAI.NumberTheory.Langlands.Tensor.CurvatureAPI
public import OAI.NumberTheory.Langlands.Tensor.PlacementAPI
import OAI.NumberTheory.Langlands.Tensor.HeightProof.Cube
import OAI.NumberTheory.Langlands.Tensor.HeightProof.NoFlash
import OAI.NumberTheory.Langlands.Tensor.HeightProof.OfTile

/-!
# The Euclidean height argument

P1 `tensor:height`, for our unblocked Modular relation.
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor

variable [SpectrumAPI] [ModularAPI] [PoweringAPI] [ExtensionAPI]
  [ModularExtensionAPI] [CurvatureAPI] [PlacementAPI] [ModularMinimalAPI]

open HeightProof

/-- The height estimate for a minimal modular Euclidean system. -/
theorem Price.ModularMinimal.heightBound
    {K : Type} [Field K] [NumberField K]
    {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    {H : Price X K} (hm : H.ModularMinimal Modular) :
    H.HeightBound := by
  rcases subsingleton_or_nontrivial X with _ | _
  · exact height_subsingleton hm.toLaw
  apply height_of_no_tile hm.toLaw
  rintro S ⟨t⟩
  obtain ⟨W,b,flash⟩ := cube t hm hm.homogeneous
  obtain ⟨p,hp,respects⟩ := W.center
  exact no_flash W.pos W.op hp respects flash

theorem euclideanHeight_of_rational [FlatsAPI]
    (h : Comparisons.Flats (Modular (K := ℚ))) :
    EuclideanHeight := by
  intro K _ _ _ X _ _ _
  have h' : Comparisons.Flats (Modular (K := K)) :=
    h.ascend ModularAPI.rules ModularAPI.saturated (algebraMap ℚ K) ModularAPI.rational
  obtain ⟨p,hp,hr⟩ := h'.general X
  obtain ⟨q,hq,_⟩ := hp.modularMinimal hr
  exact ⟨q,hq.toMetricLaw,hq.homogeneous,hq.heightBound⟩

end OAI.NumberTheory.Langlands.Tensor
