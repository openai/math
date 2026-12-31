module

public import OAI.NumberTheory.Langlands.PhaseCore

/-!
# A finite measure encoding mass, charge and sine tests

Shared API to use for ordinary prices, delayed prices and ultralimits.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

open MeasureTheory Filter Topology
open scoped Real

/-- A measure realizing some numerical phase data. -/
structure PhaseLaw (μ : Measure ℝ) (m : ℝ) (z : ℂ) (r : ℝ → ℝ) : Prop where
  bounded : ∃ a b : ℝ, ∀ᵐ x ∂μ, x ∈ Set.Icc a b
  mass : μ.real Set.univ = m
  charge : ∫ x, ray x ∂μ = z
  test (p : ℝ) : sineTransform μ p = r p

lemma Price.phaseLaw {C : TriCat} (P : Price C) (X : C) :
    PhaseLaw (P.τ X) (P.mass X) (P.Z X) (fun p => P.r p X) where
  bounded := by obtain ⟨a, b, h⟩ := P.bounded X; exact ⟨_, _, P.ae_Icc_of_ioc h⟩
  mass := P.real_τ_univ X
  charge := P.integral_ray X
  test p := (P.r_eq_sineTransform p X).symm

lemma integrable_ray (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable ray μ :=
  Integrable.of_bound continuous_ray.aestronglyMeasurable 1
    (Eventually.of_forall fun x => (norm_ray x).le)

namespace PhaseLaw

variable {μ : Measure ℝ} {m : ℝ} {z : ℂ} {r : ℝ → ℝ} (h : PhaseLaw μ m z r)
  {a b p d : ℝ}

include h

lemma nonneg : 0 ≤ m := by rw [← h.mass]; exact measureReal_nonneg

lemma r_nonneg (p : ℝ) : 0 ≤ r p := by rw [← h.test]; apply sineTransform_nonneg

variable [IsFiniteMeasure μ]

lemma zero_iff : m = 0 ↔ μ = 0 := by
  rw [← h.mass, measureReal_eq_zero_iff, Measure.measure_univ_eq_zero]

lemma r_le (p : ℝ) : r p ≤ m := by rw [← h.test, ← h.mass]; apply sineTransform_le

omit [IsFiniteMeasure μ] in
lemma norm_le : ‖z‖ ≤ m := by
  rw [← h.charge, ← h.mass]
  exact (norm_integral_le_integral_norm _).trans (by simp)

lemma r_eq_zero_iff : r p = 0 ↔ ∀ᵐ x ∂μ, x ∉ Set.Ioo p (p + 1) := by
  rw [← h.test, sineTransform_eq_zero_iff]

lemma abs_r_sub_le (p q : ℝ) : |r p - r q| ≤ π * |p - q| * m := by
  rw [← h.test, ← h.test, ← h.mass]
  exact abs_sineTransform_sub_le ..

lemma continuous_r : Continuous r := by
  rw [← funext h.test]
  exact continuous_sineTransform μ

lemma ge_iff : (∀ᵐ x ∂μ, p ≤ x) ↔ ∀ q, q + 1 < p → r q = 0 := by
  constructor
  · intro hp q hq
    apply h.r_eq_zero_iff.mpr
    filter_upwards [hp] with x hx hx'
    exact (hq.trans_le hx).not_gt hx'.2
  · intro hr
    have h' : ∀ᵐ x ∂μ, ∀ q : ℚ, (q:ℝ) + 1 < p → x ∉ Set.Ioo (q:ℝ) (q + 1) :=
      ae_all_iff.mpr fun q => ae_all_iff.mpr fun hq => h.r_eq_zero_iff.mp (hr q hq)
    filter_upwards [h'] with x hx
    by_contra! hp
    obtain ⟨q, h₁, h₂⟩ :=
      exists_rat_btwn (show x-1 < min (p-1) x by rw [lt_min_iff]; constructor <;> linarith)
    rw [lt_min_iff] at h₂
    exact hx q (by linarith) ⟨h₂.2, by linarith⟩

lemma le_iff : (∀ᵐ x ∂μ, x ≤ p) ↔ ∀ q, p < q → r q = 0 := by
  constructor
  · intro hp q hq
    apply h.r_eq_zero_iff.mpr
    filter_upwards [hp] with x hx hx'
    exact (hx.trans_lt hq).not_gt hx'.1
  · intro hr
    have h' : ∀ᵐ x ∂μ, ∀ q : ℚ, p < (q:ℝ) → x ∉ Set.Ioo (q:ℝ) (q + 1) :=
      ae_all_iff.mpr fun q => ae_all_iff.mpr fun hq => h.r_eq_zero_iff.mp (hr q hq)
    filter_upwards [h'] with x hx
    by_contra! hp
    obtain ⟨q, h₁, h₂⟩ :=
      exists_rat_btwn (show max p (x-1) < x by rw [max_lt_iff]; constructor <;> linarith)
    rw [max_lt_iff] at h₁
    exact hx q h₁.1 ⟨h₂, by linarith⟩

lemma cos_mul_mass_le (hd : d ≤ 1)
    (hp : ∀ᵐ x ∂μ, x ∈ Set.Icc (p - d) (p + d)) :
    Real.cos (π * d) * m ≤ turnRe p z := calc
  _ = ∫ _x : ℝ, Real.cos (π * d) ∂μ := by simp [integral_const, h.mass, mul_comm]
  _ ≤ ∫ x, turnReCLM p (ray x) ∂μ := by
    apply integral_mono_ae (integrable_const _) ((turnReCLM p).integrable_comp (integrable_ray μ))
    filter_upwards [hp] with x hx
    rw [turnReCLM_apply, turnRe_ray]
    exact cos_pi_mul_le (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) hd
  _ = _ := by rw [(turnReCLM p).integral_comp_comm (integrable_ray μ), h.charge]; rfl

lemma r_eq_im (hp : ∀ᵐ x ∂μ, x ∈ Set.Icc p (p + 1)) :
    r p = turnIm p z := by
  rw [← h.test, sineTransform, ← turnImCLM_apply, ← h.charge,
    ← (turnImCLM p).integral_comp_comm (integrable_ray μ)]
  apply integral_congr_ae
  filter_upwards [hp] with x hx
  rw [turnImCLM_apply, turnIm_ray]
  exact sineHat_of_mem ⟨sub_nonneg.mpr hx.1, by linarith [hx.2]⟩

lemma sector (hab : a < b) (hw : b < a + 1)
    (hp : ∀ᵐ x ∂μ, x ∈ Set.Ioc a b) (hm : m ≠ 0) :
    ∃ p ∈ Set.Ioc a b, 0 < ‖z‖ ∧ z = (‖z‖ : ℂ) * ray p := by
  have ha : 0 < turnIm a z := by
    have h' : ∀ᵐ x ∂μ, x ∈ Set.Ioo a (a + 1) :=
      hp.mono fun _ hx => ⟨hx.1, hx.2.trans_lt hw⟩
    rw [← h.r_eq_im (h'.mono fun _ hx => Set.Ioo_subset_Icc_self hx)]
    refine (h.r_nonneg a).lt_of_ne' ?_
    have : NeZero μ := ⟨h.zero_iff.not.mp hm⟩
    intro hz
    obtain ⟨x, h₁, h₂⟩ := (h'.and (h.r_eq_zero_iff.mp hz)).exists
    exact h₂ h₁
  have hb : turnIm b z ≤ 0 := by
    rw [← sub_add_cancel b 1, turnIm_add_one, ← h.r_eq_im, neg_nonpos]
    · exact h.r_nonneg _
    · rw [sub_add_cancel]
      exact hp.mono fun _ hx => ⟨by linarith [hx.1], hx.2⟩
  obtain ⟨p, hp', he⟩ := exists_onRay_of_turnIm_pos_nonpos hab ha hb
  exact ⟨p, hp', ha.trans_le ((le_abs_self _).trans (abs_turnIm_le a z)), he⟩

lemma integral_close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : Integrable f μ) {v : E} {c : ℝ} (hc : ∀ᵐ x ∂μ, ‖f x - v‖ ≤ c) :
    ‖(∫ x, f x ∂μ) - m • v‖ ≤ c * m := by
  rw [← h.mass, ← integral_const, ← integral_sub hf (integrable_const _)]
  exact norm_integral_le_of_norm_le_const hc

lemma norm_sub_mass_smul (hp : ∀ᵐ x ∂μ, x ∈ Set.Icc (p - d) (p + d)) :
    ‖z - m • ray p‖ ≤ π * d * m := by
  rw [← h.charge]
  apply h.integral_close (integrable_ray μ)
  filter_upwards [hp] with x hx
  apply (norm_ray_sub_le x p).trans (mul_le_mul_of_nonneg_left _ Real.pi_pos.le)
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]

lemma abs_r_sub_mass_mul (hp : ∀ᵐ x ∂μ, x ∈ Set.Icc (p - d) (p + d)) (q : ℝ) :
    |r q - m * sineHat (p - q)| ≤ π * d * m := by
  rw [← h.test, ← Real.norm_eq_abs]
  apply h.integral_close (integrable_sineHat_sub μ q)
  filter_upwards [hp] with x hx
  rw [Real.norm_eq_abs]
  apply (abs_sineHat_sub_sineHat_le ..).trans (mul_le_mul_of_nonneg_left _ Real.pi_pos.le)
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2]

end PhaseLaw
end OAI.NumberTheory.Langlands
