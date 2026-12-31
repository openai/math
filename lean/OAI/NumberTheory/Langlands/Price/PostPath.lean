module

public import OAI.NumberTheory.Langlands.Price.PostTilt
import OAI.NumberTheory.Langlands.Price.D

/-! Path estimate for postage. -/

namespace OAI.NumberTheory.Langlands.Price

public lemma post_test (k p : ℝ) (hk : 0 ≤ k) (z : ℂ) :
    ∃ t : ℂ, ‖t‖ * k ≤ 1/4 ∧ ‖z‖ = 4 * (k+1) * turnIm p (t*z) := by
  by_cases e : z = 0
  · exact ⟨0, by simp, by simp [e]⟩
  let b := ‖z‖ / (4*(k+1))
  have d : 0 < 4*(k+1) := by positivity
  have hz := norm_pos_iff.mpr e
  have bp : 0 < b := div_pos hz d
  have hb : b * (4*(k+1)) = ‖z‖ := div_mul_cancel₀ _ d.ne'
  refine ⟨(ray p * (b * Complex.I)) / z, ?_, ?_⟩
  · rw [norm_div, norm_mul, norm_mul, norm_ray, Complex.norm_I, Complex.norm_real,
      one_mul, mul_one, Real.norm_of_nonneg bp.le, div_mul_eq_mul_div, div_le_iff₀ hz]
    linarith
  · rw [div_mul_cancel₀ _ e, turnIm_ray_mul, sub_self, turnIm_ofReal_mul, turnIm_zero_left,
      Complex.I_im, mul_one]
    linarith

variable {C : TriCat.{0}} {P : Price C} {W : C → ℂ} {k : ℝ} {X Y : C}

public lemma post_path [Deformation] (pc : P.Complete) (h : P.Capped W k)
    (path : ∀ (Q : Price C) (p : ℝ), Q.D p X ≤ Q.D p Y) (p : ℝ) :
    ‖P.postage W p X - P.postage W p Y‖ ≤ P.allowance k p Y := by
  obtain ⟨t, ht, e⟩ := post_test k p h.nn (P.postage W p X - P.postage W p Y)
  rw [e, mul_sub, turnIm_sub, allowance, show (256:ℝ) * (k+1) = 4 * (k+1) * 64 by ring,
      mul_assoc _ 64]
  refine mul_le_mul_of_nonneg_left ?_ (by have := h.nn; positivity)
  obtain ⟨Q,-,approx⟩ := post_tilt pc h ht
  have r : P.r (p-1/2) X ≤ P.r (p-1/2) Y := by
    rw [r_eq, r_eq]
    exact add_le_add (path _ _) (path _ _)
  have d : P.D p Y - P.D p X ≤ P.r p Y := by
    have z := P.r_nonneg p X
    rw [r_eq] at z ⊢
    linarith [path P (p+1)]
  linarith [(abs_le.mp (approx p X)).1, (abs_le.mp (approx p Y)).2, path Q p,
    P.r_nonneg p Y, P.r_nonneg (p-1/2) Y]

end OAI.NumberTheory.Langlands.Price
