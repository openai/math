module

public import OAI.NumberTheory.Langlands.TimeMode.Mode
public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import OAI.NumberTheory.Langlands.Comp
public import OAI.NumberTheory.Langlands.Schatten.Basic
import OAI.NumberTheory.Langlands.UDual.FourierComp
import OAI.NumberTheory.Langlands.CompactFourierBasic
import OAI.NumberTheory.Langlands.Schatten.Matrix
import OAI.Analysis.Langlands.Integral

/-!
# Mode blocks in the trace

Compatibility with pullback from compact quotient. Using compact Fourier
coefficient pullback (including Peter–Weyl vanishing) and invariance of
Hilbert–Schmidt norm; avoids choosing compatible unitary models.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.TimeMode

open Analysis.Langlands MeasureTheory.Langlands

open TimeGroup _root_.MeasureTheory Schatten
open scoped Frobenius

variable {K G : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Average on one block. -/
public def traceBlock (p : TimeMode K) (f : TimeGroup K → ℂ) : p.Space →L[ℂ] p.Space :=
  matrixOp (p.urep.fourier (kappa K) f)

public lemma traceBlock_apply (p : TimeMode K) {f : TimeGroup K → ℂ}
    (hf : Integrable f (kappa K)) (v : p.Space) :
    traceBlock p f v = ∫ z, f z • p.act z⁻¹ v ∂kappa K := by
  let L : p.urep.Mat →L[ℂ] p.Space :=
    (ContinuousLinearMap.apply ℂ p.Space v).comp matrixOp.toContinuousLinearMap
  refine (L.integral_comp_comm (p.urep.integrable_fourier hf)).symm.trans ?_
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ map_smul L _ _)

public lemma trace_traceBlock (p : TimeMode K) {f : TimeGroup K → ℂ}
    (hf : Integrable f (kappa K)) :
    trace (traceBlock p f) = ∫ z, f z * p.char z⁻¹ ∂kappa K := by
  rw [traceBlock, trace_matrixOp, URep.fourier,
    ← integral_matrix_trace (p.urep.integrable_fourier hf)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ Matrix.trace_smul _ _)

private def temporal (f : TimeGroup K → ℂ) (t : ℝ) (k : K) : ℂ :=
  ∫ x : Multiplicative ℝ, f (x,k) * timeChar t x

private lemma temporal_int {f : TimeGroup K → ℂ} (hf : Integrable f (kappa K)) (t : ℝ) :
    Integrable (temporal f t) (haarProb K) := by
  have hi : Integrable (fun z ↦ f z * timeChar t z.1) (volume.prod (haarProb K)) :=
    hf.mul_bdd ((timeChar t).continuous.comp continuous_fst).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ (norm_timeChar ..).le)
  exact hi.integral_prod_right

private lemma via_temporal (p : TimeMode K) {f : TimeGroup K → ℂ} (hf : Integrable f (kappa K)) :
    traceBlock p f = matrixOp (p.1.fourier (temporal f p.2)) := by
  have he z : p.urep.ρ z⁻¹ = timeChar p.2 z.1 • p.1.ρ z.2⁻¹ := by
    rw [← ρ, ρ_apply, Prod.fst_inv, timeChar_inv, neg_neg]; rfl
  unfold traceBlock URep.fourier
  apply congrArg matrixOp
  refine (integral_prod_symm (μ := volume) (ν := haarProb K) _
    (p.urep.integrable_fourier hf)).trans ?_
  simp only [he, ← mul_smul, integral_smul_const]
  rfl

variable (π : K →ₜ* G) (hs : Function.Surjective π)

include hs in
public lemma traceBlock_pull_zero [T2Space G] (p : TimeMode K)
    (hne : ∀ ρ : UDual G, ρ.comp π hs ≠ p.1)
    {f : TimeGroup G → ℂ} (hf : Integrable f (kappa G)) :
    traceBlock p (f ∘ map π) = 0 := by
  rw [via_temporal p ((kappa_preserving π hs).integrable_comp_of_integrable hf)]
  have h := UDual.fourier_comp_eq_zero hs
    (fun ρ ↦ ⟨_, hne ρ, ρ.char_comp π hs⟩) (temporal_int hf p.2)
  exact (congrArg matrixOp h).trans (map_zero _)

private lemma hs_pull (ρ : UDual G) (t : ℝ)
    {f : TimeGroup G → ℂ} (hf : Integrable f (kappa G)) :
    hsNorm (traceBlock ⟨ρ.comp π hs, t⟩ (f ∘ map π)) =
      hsNorm (traceBlock ⟨ρ,t⟩ f) := by
  erw [via_temporal _ ((kappa_preserving π hs).integrable_comp_of_integrable hf),
    via_temporal _ hf, hsNorm_matrixOp, hsNorm_matrixOp]
  have hc := ρ.char_comp π hs
  exact (congrArg norm (UDual.fourier_comp hs hc (temporal_int hf t))).trans
    (UDual.norm_pullMat hs hc _)

public lemma traceNorm_traceBlock_pull (ρ : UDual G) (t : ℝ)
    {f : TimeGroup G → ℂ} (hf : Integrable f (kappa G)) :
    traceNorm (traceBlock ⟨ρ.comp π hs, t⟩ (f ∘ map π)) ≤
      ρ.dim * ‖traceBlock ⟨ρ,t⟩ f‖ := by
  refine (traceNorm_le_hsNorm_finite_dom _).trans ?_
  have da : Module.finrank ℂ (ρ.comp π hs).Space = ρ.dim :=
    finrank_euclideanSpace_fin.trans (ρ.dim_comp π hs)
  rw [hs_pull π hs ρ t hf]
  refine (mul_le_mul_of_nonneg_left (hsNorm_le_finite_dom _) (Real.sqrt_nonneg _)).trans ?_
  change Real.sqrt (Module.finrank ℂ (ρ.comp π hs).Space) *
    (Real.sqrt (Module.finrank ℂ ρ.Space) * _) ≤ _
  rw [da, show Module.finrank ℂ ρ.Space = _ from finrank_euclideanSpace_fin,
    ← mul_assoc, Real.mul_self_sqrt (by positivity)]

end OAI.NumberTheory.Langlands.TimeMode
