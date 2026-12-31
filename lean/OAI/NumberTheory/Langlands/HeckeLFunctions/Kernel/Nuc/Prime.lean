module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Cost
import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Witness
import OAI.NumberTheory.Langlands.SchattenFinite

/-!
# The trace-norm weight w'

Paper 3 §28
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc

open _root_.MeasureTheory TimeGroup Schatten FundamentalCurve _root_.OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Bracket
open scoped NNReal ENNReal

variable {K : Type} [Group K] [TopologicalSpace K]

/-- Normalized trace-norm defect. -/
def defect' (ρ : UDual K) (t : ℝ) (z : TimeGroup K) : ℝ≥0∞ :=
  eTraceNorm (gap ρ t z) / ρ.dim

variable [MeasurableSpace K] [Wave K]

def weight' (ρ : UDual K) (t : ℝ) : ℝ≥0∞ :=
  1 + ∫⁻ z, defect' ρ t z ∂nearOmega K

lemma one_le_weight' (ρ : UDual K) (t : ℝ) : 1 ≤ weight' ρ t := le_self_add

variable [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K]

variable (K) in
def weightedGauge' : Gauge K :=
  fun f => ∑' ρ : UDual K, (ρ.dim : ℝ≥0∞) * ∫⁻ t, weight' ρ t * fee f ρ t

variable (K) in
/-- Uniform equivalence of weights. -/
structure PrimeBound : Prop where
  le (ρ : UDual K) (t) : weight ρ t ≤ weight' ρ t
  ge : ∃ c : ℝ≥0, ∀ (ρ : UDual K) (t), weight' ρ t ≤ c * (weight ρ t : ℝ≥0∞)

omit [MeasurableSpace K] [Wave K] [BorelSpace K] in
lemma loss_le_defect' (ρ : UDual K) (t z) :
    loss ρ t z ≤ defect' ρ t z := by
  rw [defect', ENNReal.le_div_iff_mul_le
    (Or.inl (by exact_mod_cast (dim_pos ρ).ne')) (Or.inl (by simp)), mul_comm]
  have e : -(trace (gap ρ t z)).re = (ρ.dim : ℝ) * (1 - (char ρ t z).re) := by
    rw [gap, (isTraceClass_of_finite_dom _).trace_sub (isTraceClass_of_finite_dom _),
      xi_trace, xi_trace, (good ρ t).one]
    simp; ring
  have h := ((neg_le_abs _).trans (Complex.abs_re_le_norm _)).trans
    (isTraceClass_of_finite_dom (gap ρ t z)).norm_trace_le
  replace h := ENNReal.ofReal_le_ofReal h
  rw [e, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
    (isTraceClass_of_finite_dom _).ofReal_traceNorm] at h
  exact h

omit [BorelSpace K] in
lemma compare_defect' (e : Energy.Estimates K) {c} (h : DefectBound (K := K) c) :
    PrimeBound K where
  le ρ t := by
    rw [weight', weight_eq e _ _ (good ρ t)]
    exact add_le_add le_rfl (lintegral_mono (loss_le_defect' ρ t))
  ge := by
    refine ⟨1+c, fun ρ t => ?_⟩
    rw [weight', ENNReal.coe_add, ENNReal.coe_one, add_mul, one_mul]
    refine add_le_add ?_ ?_
    · rw [weight_eq e _ _ (good ρ t)]
      exact le_self_add
    unfold defect'
    have hn : (ρ.dim : ℝ≥0∞) ≠ 0 := by exact_mod_cast (dim_pos ρ).ne'
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hn), ← div_eq_mul_inv, ENNReal.div_le_iff
      hn (by simp), mul_comm]
    exact h ρ t

omit [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K] in
lemma PrimeBound.finite (h : PrimeBound K) (ρ : UDual K) (t) : weight' ρ t < ⊤ :=
  let ⟨_,e⟩ := h.ge
  (e ρ t).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.coe_lt_top)

theorem PrimeBound.gauge (h : PrimeBound K) :
    ∃ c : ℝ≥0, ∀ f, weightedGauge K f ≤ weightedGauge' K f ∧
      weightedGauge' K f ≤ c * weightedGauge K f := by
  obtain ⟨c,e⟩ := h.ge
  refine ⟨c, fun f => ?_⟩
  rw [weightedGauge_eq, weightedGauge', ← ENNReal.tsum_mul_left]
  refine ⟨ENNReal.tsum_le_tsum fun ρ => ?_, ENNReal.tsum_le_tsum fun ρ => ?_⟩
  · exact mul_le_mul_right (lintegral_mono fun t => mul_le_mul_left (h.le ρ t) _) _
  rw [mul_left_comm, modePrice, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine mul_le_mul_right (lintegral_mono fun t => ?_) _
  rw [← mul_assoc]
  exact mul_le_mul_left (e ρ t) _

omit [MeasurableSpace K] [Wave K] [IsTopologicalGroup K] [CompactSpace K] [BorelSpace K] in
lemma continuous_defect' (ρ : UDual K) : Continuous (Function.uncurry (defect' ρ)) := by
  have c : Continuous (Function.uncurry (gap ρ)) :=
    (continuous_xi_joint _).sub
      ((continuous_xi_joint _).comp (continuous_fst.prodMk continuous_const))
  have c' : Continuous (eTraceNorm (𝕜 := ℂ) (E := ρ.Space) (F := ρ.Space)) := by
    convert (TC.ofFiniteDom ℂ ρ.Space ρ.Space).continuous.enorm using 1
    exact funext fun x => TC.eTraceNorm_val (TC.ofFiniteDom ℂ _ _ x)
  exact (ENNReal.continuous_div_const ρ.dim (by exact_mod_cast (dim_pos ρ).ne')).comp (c'.comp c)

omit [IsTopologicalGroup K] [CompactSpace K] in
lemma measurable_weight' [SFinite (Wave.omega K)] (ρ : UDual K) :
    Measurable (weight' ρ) := by
  unfold weight' nearOmega
  exact measurable_const.add (continuous_defect' ρ).measurable.lintegral_prod_right

lemma weightedGauge'_smul (c : ℂ) (f) :
    weightedGauge' K (c • f) = ‖c‖ₑ * weightedGauge' K f := by
  rw [weightedGauge', weightedGauge', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun ρ => ?_
  rw [mul_left_comm, ← lintegral_const_mul' ‖c‖ₑ _ (by simp)]
  congr 1
  refine lintegral_congr fun t => ?_
  rw [fee, fee, (transform_view ρ).smul, eTraceNorm_smul, mul_left_comm]

lemma weightedGauge'_add [SFinite (Wave.omega K)] {f g}
    (hf : Test f) (hg : Test g) :
    weightedGauge' K (f+g) ≤ weightedGauge' K f + weightedGauge' K g := by
  unfold weightedGauge'
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ρ => ?_
  have h : Measurable (fun t => weight' ρ t * fee f ρ t) :=
    (measurable_weight' _).mul (measurable_fee hf _)
  rw [← mul_add, ← lintegral_add_left h]
  refine mul_le_mul_right (lintegral_mono fun t => ?_) _
  rw [← mul_add, fee, (transform_view ρ).add hf hg]
  exact mul_le_mul_right (eTraceNorm_add_le ..) _

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc
