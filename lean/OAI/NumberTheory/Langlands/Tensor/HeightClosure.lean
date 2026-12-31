module

public import OAI.NumberTheory.Langlands.Tensor.Height
public import OAI.NumberTheory.Langlands.Tensor.Modular
public import OAI.NumberTheory.Langlands.Tensor.MinimalAPI
public import OAI.NumberTheory.Langlands.Tensor.Reduction
import OAI.NumberTheory.Langlands.Tensor.Sums
import OAI.NumberTheory.Langlands.Tensor.HeightProofFinal
import OAI.NumberTheory.Langlands.Tensor.ModularClosure
import OAI.NumberTheory.Langlands.Tensor.PoweringClosure
import OAI.NumberTheory.Langlands.Tensor.SpectrumClosure
import OAI.NumberTheory.Langlands.Tensor.FlatsClosure
import OAI.NumberTheory.Langlands.Tensor.MinimalClosure
import OAI.NumberTheory.Langlands.Tensor.SpectrumExtensionClosure
import OAI.NumberTheory.Langlands.Tensor.CurvatureExtensionClosure
import OAI.NumberTheory.Langlands.Tensor.CurvatureClosure
import OAI.NumberTheory.Langlands.Tensor.PlacementClosure
import OAI.NumberTheory.Langlands.Tensor.WidthClosure
import OAI.Geometry.Langlands.EF.Closure

/-!
# Euclidean height: stronger form

P1 `tensor:minimal`, `tensor:height` (for our **unblocked** modular
comparison). Includes the geometric rules and height bound for every
such minimal system, not just existence of a good geometric system.
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor

open Geometry.Langlands Langlands

variable {K : Type} [Field K] [NumberField K]

section
attribute [local instance] modularAPI poweringAPI spectrumAPI extensionAPI modularExtensionAPI
  curvatureAPI placementAPI modularMinimalAPI flatsAPI widthAPI

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Existence of a minimal modular Euclidean system (depends on EF). -/
theorem exists_modularMinimal :
    ∃ H : Price X K, H.ModularMinimal Modular := by
  have h' : Comparisons.Flats (Modular (K := K)) :=
    EF.rational.ascend ModularAPI.rules ModularAPI.saturated (algebraMap ℚ K) ModularAPI.rational
  obtain ⟨p, hp, hr⟩ := h'.general X
  obtain ⟨H, hm, -⟩ := hp.modularMinimal hr
  exact ⟨H, hm⟩

/-- Geometric and height-bound properties of a minimal modular Euclidean system. -/
theorem minimal_height [FiniteDimensional ℝ X] {H : Price X K}
    (hm : H.ModularMinimal Modular) :
    H.GaussianLaw .trivial ∧ H.Homogeneous ∧ H.EuclideanMotion ∧ H.HeightBound :=
  ⟨hm.gaussianLaw rfl, hm.homogeneous, hm.euclideanMotion rfl, hm.heightBound⟩

end

open Filter _root_.NumberField

/-- The height bound in the form `tensor:height`. -/
theorem Price.HeightBound.eventually {X α : Type} {H : Price X K} (hb : H.HeightBound)
    [Finite α] (A : Format X α) {t : α → K} (ht : t ≠ 0)
    {S : Finset (Place K)} (ha : ∀ v : InfinitePlace K, v.toPlace ∈ S)
    (hf : ∀ v : FinPlace K, v.toPlace ∉ S → ∀ i, v.toPlace.abv (t i) ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) {a : Place K → ℝ}
    (hn : ∑ v ∈ S, v.weight * a v < 0) :
    ∀ᶠ n : ℕ in atTop, ¬ (∀ v ∈ S,
      ∃ z, H.eval (A.pow n) z ≤
          ↑((n : ℝ) * ((H.eval A t).unbotD 0 - δ)) ∧
        v.tariff.vec (tpow t n - z) ≤ ↑((n : ℝ) * a v)) := by
  apply not_frequently.mp
  intro often
  apply not_lt_of_ge (hb A _ ht S a δ hδ often)
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (height_le (s := S) ?_) (by linarith)
  rintro (v | v) hv
  · exact v.logF_nonpos_iff.mpr (hf v hv)
  · exact (hv (ha v)).elim

end OAI.NumberTheory.Langlands.Tensor
