module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Refract
public import OAI.NumberTheory.Langlands.Param.FiniteArtinDefs
import OAI.NumberTheory.Langlands.Nose
import OAI.NumberTheory.Langlands.Param.EulerPart
import OAI.NumberTheory.Langlands.SwanParam
import OAI.NumberTheory.Langlands.AverageParam
import OAI.NumberTheory.Langlands.UnitaryCore
import OAI.NumberTheory.Langlands.ParamRoots

/-!
# Formula for positive real combinations of characters
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Refract

open WeilDegree UpperRam _root_.MeasureTheory

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
variable {I : Type} [Fintype I]
  {P : I → Param (W × SU2)} {a : I → ℝ} {θ : W × SU2 → ℝ}
  (h : ∀ g, θ g = ∑ i, a i * ((P i).char g).re)
include h

private lemma ker (w : W) :
    kernel θ w = ∑ i, a i * ((P i).kerPart.char w).re := by
  have e : (fun x => θ (w, x)) = ∑ i, a i • (fun x => ((P i).char (w, x)).re) := by
    funext x; simp [h]
  rw [kernel, e, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  congr 1
  simpa only [one_mul] using (P i).nose_char w 1

variable [MeasurableSpace W] [BorelSpace W]

omit h in
private lemma weighted {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (a : I → ℝ) (f : I → X → ℂ) (hf : ∀ i, Continuous (f i)) :
    (∫ x, ∑ i, a i * (f i x).re ∂μ) = ∑ i, a i * (∫ x, f i x ∂μ).re := by
  have hi (i) : Integrable (f i) μ := (hf i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  change (∫ x, ∑ i, a i * RCLike.re (f i x) ∂μ) = ∑ i, a i * RCLike.re (∫ x, f i x ∂μ)
  rw [integral_finsetSum _ (fun i _ => (hi i).re.const_mul _)]
  simp only [integral_const_mul, integral_re (hi _)]

private lemma beta_char (j : ℕ) :
    beta θ j = ∑ i, a i * ((P i).eulerPart.char ((frob W)⁻¹ ^ j)).re := by
  simp_rw [beta, ker h]
  rw [weighted _ a (fun i x => (P i).kerPart.char (scan j x))
      (fun i => (P i).kerPart.continuous_char.comp (continuous_scan j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Param.eulerPart, Param.char_fixed_eq_integral]
  simp_rw [scan, Param.char_mul_comm _ _ ((frob W)⁻¹ ^ j)]

public lemma beta_eq (j : ℕ) :
    beta θ j = ∑ i, a i * (((P i).eulerRoots.map (· ^ j)).sum).re := by
  simp_rw [beta_char h, ← Param.powerSum_roots]
  rfl

private lemma beta_zero :
    beta θ 0 = ∑ i, a i * (P i).eulerPart.dim := by simp [beta_char h]

variable [UpperRam W]

private lemma defect_eq (r : ℝ) :
    defect θ r = ∑ i, a i * (P i).weilPart.rep.ramCodim r := by
  let U := ram (W := W) r
  have he (u : U) :
      θ (u.val, 1) = ∑ i, a i * ((P i).weilPart.char u.val).re := by
    simp only [h, Param.char_weilPart_on_inertia _ (ram_le _ _ u.prop)]
  simp_rw [defect, he]
  rw [weighted _ a (fun i (u : U) => (P i).weilPart.char u.val)
      (fun i => (P i).weilPart.continuous_char.comp continuous_subtype_val),
    h, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Param.fixedDim_eq_integral]
  simp [FRep.ramCodim, mul_sub, U]

omit h [MeasurableSpace W] [BorelSpace W] in
private lemma integrable (P : Param (W × SU2)) (a : ℝ) :
    IntegrableOn (fun r => a * P.weilPart.rep.ramCodim r) (Set.Ioi 0) :=
  P.weilPart.ramFinite_rep.integrable.const_mul _

public lemma cond_eq : cond θ = ∑ i, a i * (P i).artin := by
  simp_rw [cond, beta_zero h, defect_eq h]
  rw [h, integral_finsetSum _ (fun _ _ => integrable _ _)]
  simp only [integral_const_mul, Param.artin, Param.swan, FRep.swan, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp

public lemma visible (ha : ∀ i, 0 ≤ a i) : Visible θ where
  continuous := by
    rw [funext h]
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (Complex.continuous_re.comp (P i).continuous_char)
  continuous_kernel := by
    rw [funext (ker h)]
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul (Complex.continuous_re.comp (P i).kerPart.continuous_char)
  integrable := by
    simp_rw [show defect θ = _ from funext (defect_eq h)]
    exact integrable_finsetSum _ fun _ _ => integrable _ _
  beta_le := by
    rw [beta_zero h, h]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ha i)
    simpa using (P i).dim_eulerPart_le
  bound u := by
    rw [h, h]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (ha i)
    let f : inertia W →ₜ* W × SU2 :=
      (ContinuousMonoidHom.inl ..).comp ⟨(inertia W).subtype, continuous_subtype_val⟩
    apply (Complex.re_le_norm _).trans
    simp
    have e := ((P i).comp f).unitary_of_compact.norm_char_le u
    rw [Param.dim_comp, Param.char_comp] at e
    exact e

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Refract
