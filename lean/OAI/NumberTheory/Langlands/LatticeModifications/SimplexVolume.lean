module

public import OAI.NumberTheory.Langlands.LatticeModifications.SimplexBasic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! The simplex volume formula. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open MeasureTheory Real
open scoped ENNReal Pointwise

variable {ι : Type*} [Fintype ι] {v : ι → ℝ}

/-
Integrate `exp(-(v·x))` over the orthant two ways: as product of 1-d
integrals and as integral of slice masses. Use Tonelli to exchange.
-/

private theorem lintegral_eval {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {c : ℝ} {f : α → ℝ} (hc : 0 < c) (h : ∫ x, f x ∂μ = c) (hf : 0 ≤ᵐ[μ] f) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal c := by
  have hi : Integrable f μ := by
    by_contra h'
    have := integral_undef h'
    rw [this] at h
    exact hc.ne h
  exact (ofReal_integral_eq_lintegral_ofReal hi hf).symm.trans (congrArg _ h)

private theorem product_eval (hv : ∀ i, 0 < v i) :
    ∫⁻ g in Set.Ici 0, ENNReal.ofReal (exp (-(v ⬝ᵥ g))) =
      ENNReal.ofReal ((∏ i, v i)⁻¹) := by
  refine lintegral_eval (inv_pos.mpr (Finset.prod_pos fun i _ => hv i)) ?_
    (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
  simp_rw [dotProduct, ← Finset.sum_neg_distrib, Real.exp_sum]
  have h : Set.Ici (0 : ι → ℝ) = Set.univ.pi (fun _ => Set.Ici 0) := by
    ext; simp only [Set.mem_Ici, Set.mem_pi, Set.mem_univ, forall_const]; rfl
  rw [h, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i x => exp (-(v i * x))),
    ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [integral_Ici_eq_integral_Ioi]
  simpa using integral_rpow_mul_exp_neg_mul_Ioi (a := 1) zero_lt_one (hv i)

public theorem lintegral_volume_simplex_mul (hv : 0 ≤ v)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ t in Set.Ioi 0, f t * volume (simplex v t) =
      ∫⁻ g in Set.Ici 0, ∫⁻ t in Set.Ioi (v ⬝ᵥ g), f t := by
  classical
  have hc : Continuous (v ⬝ᵥ ·) := by unfold dotProduct; fun_prop
  calc
    _ = ∫⁻ t in Set.Ioi 0, ∫⁻ g in Set.Ici 0, if v ⬝ᵥ g < t then f t else 0 := by
      refine lintegral_congr fun t => ?_
      change _ = ∫⁻ g in Set.Ici 0, ({g | v ⬝ᵥ g < t} : Set _).indicator (fun _ => f t) g
      rw [lintegral_indicator, Measure.restrict_restrict, Set.inter_comm]
      · exact (setLIntegral_const _ _).symm
      all_goals exact measurableSet_lt hc.measurable measurable_const
    _ = ∫⁻ g in Set.Ici 0, ∫⁻ t in Set.Ioi 0, if v ⬝ᵥ g < t then f t else 0 := by
      refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
      exact Measurable.ite (measurableSet_lt (hc.measurable.comp measurable_snd) measurable_fst)
        (hf.comp measurable_fst) measurable_const
    _ = _ := by
      refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ici).mono fun g hg => ?_)
      change (∫⁻ t in Set.Ioi 0, (Set.Ioi (v ⬝ᵥ g)).indicator f t) = _
      rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi (dotProduct_nonneg_of_nonneg hv hg))]

public theorem volume_simplex_smul (v : ι → ℝ) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    volume (simplex v (t * b)) =
      ENNReal.ofReal (t ^ Fintype.card ι) * volume (simplex v b) := by
  have s : simplex v (t * b) = t • simplex v b := by
    have h (g : ι → ℝ) :
        t • g ∈ simplex v (t * b) ↔ g ∈ simplex v b := by
      rw [mem_simplex, mem_simplex, dotProduct_smul, smul_eq_mul, mul_lt_mul_iff_right₀ ht]
      exact and_congr_left' (forall_congr' fun _ => mul_nonneg_iff_of_pos_left ht)
    ext g
    constructor
    · intro hg
      have hgi := h (t⁻¹ • g)
      rw [smul_inv_smul₀ ht.ne'] at hgi
      exact ⟨_, hgi.mp hg, smul_inv_smul₀ ht.ne' _⟩
    · rintro ⟨x,hx,rfl⟩
      exact (h x).2 hx
  rw [s, Measure.addHaar_smul_of_nonneg _ ht.le]
  simp

private theorem volume_simplex_one (hv : ∀ i, 0 < v i) :
    volume (simplex v 1) = ENNReal.ofReal ((∏ i, v i)⁻¹ / (Fintype.card ι).factorial) := by
  let n := Fintype.card ι
  have hfac : 0 < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have hM : Measurable (fun t : ℝ => ENNReal.ofReal (t ^ n * exp (-t))) := by fun_prop
  have he : ENNReal.ofReal (n.factorial:ℝ) * volume (simplex v 1) =
      ENNReal.ofReal ((∏ i, v i)⁻¹) := by
    calc
      _ = (∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ n * exp (-t))) * volume (simplex v 1) := by
        congr 1
        refine (lintegral_eval hfac ?_ ?_).symm
        · simpa [Real.Gamma_nat_eq_factorial] using
            integral_rpow_mul_exp_neg_mul_Ioi (a := n+1) (by positivity) (r := 1) zero_lt_one
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (pow_nonneg (le_of_lt ht) _) (exp_pos _).le
      _ = ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (exp (-t)) * volume (simplex v t) := by
        rw [← lintegral_mul_const _ hM]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [mul_comm _ (exp _), ENNReal.ofReal_mul (exp_pos _).le, mul_assoc,
          ← volume_simplex_smul v _ ht, mul_one]
      _ = _ := by
        rw [lintegral_volume_simplex_mul (fun i => (hv i).le) _ (by fun_prop), ← product_eval hv]
        exact lintegral_congr fun g => lintegral_eval (exp_pos _) (integral_exp_neg_Ioi _)
          (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
  rw [ENNReal.ofReal_div_of_pos hfac,
    ENNReal.eq_div_iff (ENNReal.ofReal_pos.mpr hfac).ne' ENNReal.ofReal_ne_top]
  exact he

public theorem volume_simplex (hv : ∀ i, 0 < v i) (b : ℝ) :
    volume (simplex v b) = ENNReal.ofReal (simplexVol v b) := by
  rcases le_or_gt b 0 with h|h
  · rw [simplex_of_nonpos (fun i => (hv i).le) h, simplexVol_of_nonpos _ h,
      measure_empty, ENNReal.ofReal_zero]
  · conv_lhs => rw [← mul_one b]
    rw [volume_simplex_smul _ _ h, volume_simplex_one hv, simplexVol_of_pos _ h,
      ← ENNReal.ofReal_mul (pow_nonneg h.le _)]
    simp only [div_eq_mul_inv, mul_assoc]
    rw [mul_comm (∏ i, v i)⁻¹]

public theorem volume_real_simplex (hv : ∀ i, 0 < v i) (b : ℝ) :
    volume.real (simplex v b) = simplexVol v b := by
  rw [measureReal_def, volume_simplex hv, ENNReal.toReal_ofReal (simplexVol_nonneg hv _)]

end OAI.NumberTheory.Langlands.LatticeModifications
