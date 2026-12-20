module

public import OAI.NumberTheory.RankCircuits.Momentum.Defect
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Laplace distribution in Gaussian-Rayleigh products
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Momentum
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace Topology

def logLaw (b : ℝ) : Measure ℝ :=
  intervalLaw.map (fun u => b * log u)

instance (b) : IsProbabilityMeasure (logLaw b) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

/-- Symmetric exponential distribution with scale parameter |b|. -/
def laplace (b : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/2) • (logLaw b + logLaw (-b))

instance (b) : IsFiniteMeasure (laplace b) := by
  constructor
  simp only [laplace, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)

open Complex (I)

private lemma integral_exp_log {z : ℂ} (h : -1 < z.re) :
    (∫ u, Complex.exp (z * (log u : ℂ)) ∂intervalLaw) = 1 / (z+1) := by
  have hz : z + 1 ≠ 0 := by
    intro he
    rw [eq_neg_of_add_eq_zero_left he] at h
    simp at h
  calc _ = ∫ u : ℝ, (u : ℂ)^z ∂intervalLaw := by
              apply integral_congr_ae
              filter_upwards [intervalLaw_ae] with u hu
              rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hu.1.ne'),
                Complex.ofReal_log hu.1.le, mul_comm]
    _ = _ := by
      rw [intervalLaw, ← intervalIntegral.integral_of_le (by norm_num), integral_cpow (.inl h)]
      simp [hz]

lemma charFun_logLaw (b t : ℝ) : charFun (logLaw b) t = 1 / (b * t * I + 1) := by
  rw [logLaw, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    ← integral_exp_log (by simp)]
  congr 1
  ext u : 1
  congr 1
  push_cast; ring

lemma charFun_laplace (b t : ℝ) : charFun (laplace b) t = 1 / (↑(b*t)^2 + (1:ℂ)) := by
  have hi (a) : Integrable (fun x : ℝ => Complex.exp ((t:ℂ) * x * I)) (logLaw a) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ (fun x => ?_))
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [laplace, charFun_apply_real, integral_smul_measure, ENNReal.toReal_ofReal (by norm_num),
    integral_add_measure (hi b) (hi (-b)), ← charFun_apply_real, ← charFun_apply_real,
    charFun_logLaw, charFun_logLaw, Complex.real_smul]
  have hp : (↑(b*t):ℂ)^2 + 1 ≠ 0 := by
    exact_mod_cast (show (b*t)^2 + 1 ≠ 0 by positivity)
  push_cast at *
  have hf : ((b:ℂ)*t*I+1) * (-b*t*I+1) = ((b:ℂ)*t)^2+1 := by
    linear_combination -(b*t)^2 * Complex.I_sq
  rw [← hf] at hp ⊢
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hp
  rw [div_add_div _ _ h₁ h₂]
  ring

lemma laplace_tail {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    laplace b (Ioi a) = ENNReal.ofReal (1/2 * exp (-(a/b))) := by
  have tail (c) : logLaw c (Ioi a) =
      volume ({u | a < c * log u} ∩ Ioo 0 1) := by
    rw [logLaw, Measure.map_apply (by fun_prop) measurableSet_Ioi, intervalLaw_eq,
      Measure.restrict_apply (measurableSet_Ioi.preimage (by fun_prop))]
    rfl
  have p : {u | a < b * log u} ∩ Ioo 0 1 = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro u ⟨hu,hu0,hu1⟩
    exact not_lt.mpr ((mul_neg_of_pos_of_neg hb (log_neg hu0 hu1)).trans ha).le hu
  have n : {u | a < -b * log u} ∩ Ioo 0 1 = Ioo 0 (exp (-(a/b))) := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioo]
    rw [neg_mul, ← mul_neg, ← div_lt_iff₀' hb,
      show a/b < -log u ↔ log u < -(a/b) by constructor <;> intro <;> linarith]
    constructor
    · exact fun ⟨h,hu,_⟩ => ⟨hu,(log_lt_iff_lt_exp hu).mp h⟩
    · exact fun ⟨hu,h⟩ => ⟨(log_lt_iff_lt_exp hu).mpr h,hu,
        h.trans (exp_lt_one_iff.mpr (neg_neg_of_pos (div_pos ha hb)))⟩
  rw [laplace, Measure.smul_apply, Measure.add_apply, tail, tail, p, n, measure_empty,
    zero_add, volume_Ioo, sub_zero, smul_eq_mul, ENNReal.ofReal_mul (by norm_num)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma rayleigh_laplace (x : E) (c : ℝ) :
    ((stdGaussian E).prod intervalLaw).map
      (fun p => ⟪x, (c * rayleigh p.2) • p.1⟫) = laplace (c * ‖x‖) := by
  apply Measure.ext_of_charFun
  ext t : 1
  rw [charFun_laplace, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    integral_prod_symm]
  · rw [← integral_exp_log]
    · apply integral_congr_ae
      filter_upwards [intervalLaw_ae] with u hu
      calc _ = charFun (stdGaussian E) ((t * (c * rayleigh u)) • x) := by
                rw [charFun_apply]
                congr 1
                ext g : 1
                rw [real_inner_smul_right, real_inner_smul_right, real_inner_comm x g]
                push_cast; ring_nf
        _ = _ := by
          rw [charFun_stdGaussian, norm_smul]
          congr 1
          norm_cast
          rw [mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, mul_pow, rayleigh,
            sq_sqrt (by linarith [log_neg hu.1 hu.2])]
          ring
    · rw [← Complex.ofReal_pow, Complex.ofReal_re]
      exact (by norm_num : (-1:ℝ) < 0).trans_le (sq_nonneg _)
  · refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ (fun p => ?_))
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

end OAI.NumberTheory.RankCircuits.Momentum
