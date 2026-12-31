module

public import OAI.NumberTheory.Langlands.HilbRep.HarmonicAverage
public import OAI.NumberTheory.Langlands.HilbRep.Isotypic
public import OAI.NumberTheory.Langlands.FourierDefs
import OAI.NumberTheory.Langlands.CompactFourierBasic

/-! Fourier coefficient rule on finite-dimensional subrepresentations. -/

public section

namespace OAI.NumberTheory.Langlands.HilbRep.Unitary

open _root_.MeasureTheory TimeGroup
open scoped Analysis.Langlands.Frobenius

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {V : HilbRep (TimeGroup K)} (hu : V.Unitary)
  {f : TimeGroup K → ℂ}

include hu

lemma integrable_timeAverage (hf : Integrable f (kappa K)) (v : V) :
    Integrable (fun z => f z • V.ρ z⁻¹ v) (kappa K) := by
  have h : StronglyMeasurable (fun z => V.ρ z v) := by
    borelize V.V
    rw [stronglyMeasurable_iff_measurable_separable]
    refine ⟨(V.continuous_ρ v).measurable, ?_⟩
    obtain ⟨S, hS, he⟩ := isSigmaCompact_range (V.continuous_ρ v)
    exact he ▸ TopologicalSpace.IsSeparable.iUnion fun i => (hS i).isSeparable
  exact hf.smul_bdd ‖v‖ (h.comp_measurable measurable_inv).aestronglyMeasurable
    (ae_of_all _ fun z => (hu z⁻¹ v).le)

lemma timeAverage_apply (hf : Integrable f (kappa K)) (v : V) :
    V.timeAverage f v = ∫ z, f z • V.ρ z⁻¹ v ∂kappa K :=
  V.timeAverage_apply_of_integrable (hu.integrable_timeAverage hf) v

lemma timeAverage_from (hf : Integrable f (kappa K))
    {X : URep (TimeGroup K)} (u : V.From X) (x : X.Space) :
    V.timeAverage f (u x) = u (Matrix.toEuclideanLin (X.fourier (kappa K) f) x) := by
  let L : X.Mat →L[ℂ] V := LinearMap.toContinuousLinearMap
    (u.toLinearMap.comp ((LinearMap.applyₗ x).comp Matrix.toEuclideanLin.toLinearMap))
  change _ = L (X.fourier _ _)
  rw [URep.fourier, ← L.integral_comp_comm (X.integrable_fourier hf),
    hu.timeAverage_apply hf]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only
  rw [map_smul, ← u.apply_act]
  rfl

end OAI.NumberTheory.Langlands.HilbRep.Unitary
