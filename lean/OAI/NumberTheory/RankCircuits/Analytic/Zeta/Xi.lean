module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Charge
public import Mathlib.Probability.Moments.ComplexMGF
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Construct the entire Xi function from the degree measure. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

/-- Exponential moment on a set. -/
def cut (μ : Measure ℝ) (S : Set ℝ) (s : ℝ) :=
  ∫⁻ t in S, ep (s*t) ∂μ

lemma cut_add (μ ν : Measure ℝ) (S) (s) :
    cut (μ+ν) S s = cut μ S s + cut ν S s := by
  simp [cut]

lemma cut_neg {s : ℝ} (h : 0 < s) :
    cut volume (Iic 0) s = ENNReal.ofReal s⁻¹ := by
  unfold cut ep
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Iic h _)
    (Eventually.of_forall fun _ ↦ (exp_pos _).le), integral_exp_mul_Iic h]
  simp

lemma cut_pos {s : ℝ} (h : 1 < s) :
    cut volume (Ici 0) (1-s) = ENNReal.ofReal (s-1)⁻¹ := by
  have h' : 1 - s < 0 := by cash
  unfold cut ep
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi h' _)
      (Eventually.of_forall fun _ ↦ (exp_pos _).le),
    integral_exp_mul_Ioi h', mul_zero, exp_zero, ← neg_div_neg_eq, neg_neg, neg_sub, one_div]

variable (K : Type*) [Field K] [NumberField K]

lemma cut_reflect (s : ℝ) :
    cut (haar K + charge K) (Iic 0) s = cut (haar K + charge K) (Ici 0) (1-s) := by
  unfold cut
  rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ici,
    reflect K ((by fun_prop : Measurable (fun t ↦ ep (s*t))).indicator measurableSet_Iic)]
  congr 1; funext t
  by_cases ht : 0 ≤ t
  · simp only [indicator_of_mem (show -t ∈ Iic 0 by simpa),
      indicator_of_mem (show t ∈ Ici 0 by simpa), ← ep_add]
    congr 1; ring
  · simp [ht]

lemma cut_haar (h : moment K 2 < ⊤) (S) (s) :
    cut (haar K) S s = ENNReal.ofReal (pole K) * cut volume S s := by
  simp [cut, haar_eq K h]

lemma moment_reflect (h : moment K 2 < ⊤) {s} (hs : 1 < s) :
    moment K s = ENNReal.ofReal (pole K) * ENNReal.ofReal (s*(s-1))⁻¹ +
      (cut (charge K) (Ici 0) s + cut (charge K) (Ici 0) (1-s)) := by
  have h0 : 0 < s := by cash
  have h1 : 0 < s-1 := by cash
  have h2 := cut_reflect K s
  rw [cut_add, cut_add, cut_haar K h, cut_haar K h, cut_neg h0, cut_pos hs] at h2
  rw [show (s-1)⁻¹ = s⁻¹ + (s*(s-1))⁻¹ by field_simp; ring,
    ENNReal.ofReal_add (by positivity) (by positivity), mul_add, add_assoc] at h2
  have h3 := (ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ENNReal.ofReal_ne_top)).mp h2
  have hp : moment K s = cut (charge K) (Iic 0) s + cut (charge K) (Ici 0) s := by
    have : NullSingletonClass (charge K) := ⟨charge_atomless K h⟩
    unfold cut moment
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici, ← compl_Iic,
      lintegral_add_compl _ measurableSet_Iic]
  rw [hp, h3]
  ac_rfl

/-- Positive half of the theta integral. -/
def ray := complexMGF id ((charge K).restrict (Ici 0))

/-- Entire, symmetric completed zeta function. -/
def xi (s : ℂ) := (pole K : ℂ) + s * (s-1) * (ray K s + ray K (1-s))

lemma xi_symm (s : ℂ) : xi K (1-s) = xi K s := by
  rw [xi, xi, sub_sub_cancel]; ring

lemma xi_one : xi K 1 = pole K := by simp [xi]

lemma cut_le_moment {s t : ℝ} (h : s ≤ t) :
    cut (charge K) (Ici 0) s ≤ moment K t := by
  refine le_trans (b := cut (charge K) (Ici 0) t)
    (lintegral_mono_ae ?_) (setLIntegral_le_lintegral ..)
  exact ae_restrict_of_forall_mem measurableSet_Ici fun x hx ↦
    ep_mono (mul_le_mul_of_nonneg_right h hx)

lemma mgf_eq_cut (s : ℝ) :
    mgf id ((charge K).restrict (Ici 0)) s = (cut (charge K) (Ici 0) s).toReal := by
  rw [mgf, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ (exp_pos _).le)
    (by fun_prop)]
  rfl

lemma ray_real (s : ℝ) : ray K s = (cut (charge K) (Ici 0) s).toReal := by
  rw [ray, complexMGF_ofReal, mgf_eq_cut]

lemma ray_bound {s : ℂ} {x : ℝ} (h : s.re ≤ x) (hx : moment K x < ⊤) :
    ‖ray K s‖ ≤ (moment K x).toReal := by
  refine norm_complexMGF_le_mgf.trans ?_
  rw [mgf_eq_cut]
  exact ENNReal.toReal_mono hx.ne (cut_le_moment K h)

def FinMoments := ∀ s, 1 < s → moment K s < ⊤

lemma entire_ray (h : FinMoments K) : Differentiable ℂ (ray K) := by
  intro s
  refine (analyticAt_complexMGF ?_).differentiableAt
  have hI : integrableExpSet id ((charge K).restrict (Ici 0)) = univ := by
    refine eq_univ_of_forall fun x ↦ ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ (exp_pos _).le)]
    exact (cut_le_moment K (le_max_left x 2)).trans_lt (h _ (by cash))
  simp [hI]

lemma entire_xi (h : FinMoments K) : Differentiable ℂ (xi K) := by
  have := entire_ray K h
  unfold xi; fun_prop

lemma xi_real (h : FinMoments K) {s : ℝ} (hs : 1 < s) :
    xi K s = ↑(s*(s-1) * (moment K s).toReal) := by
  rw [xi, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_sub,
    ray_real, ray_real]
  norm_cast
  rw [moment_reflect K (h 2 (by norm_num)) hs]
  have hp : 0 < s*(s-1) := by cash
  have h1 := ((cut_le_moment K (le_refl s)).trans_lt (h s hs)).ne
  have h2 := ((cut_le_moment K (show 1-s ≤ s by cash)).trans_lt (h s hs)).ne
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add h1 h2,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ pole K from ENNReal.toReal_nonneg),
    ENNReal.toReal_ofReal (by positivity)]
  cash

end OAI.NumberTheory.RankCircuits.Zeta
