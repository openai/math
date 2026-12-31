module

public import OAI.NumberTheory.Langlands.CorrInput
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

namespace OAI.NumberTheory.Langlands.IsCorrInput

open Set MeasureTheory

variable {𝕜 E : Type*} [NormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : ℝ → E}

theorem weight (h : IsCorrInput f) {g : ℝ → 𝕜} (hg : LocallyLipschitz g) :
    IsCorrInput (fun x => g x • f x) := by
  obtain ⟨R, hR, hr⟩ := h.radius
  obtain ⟨M, hM, hm⟩ := h.bounded
  obtain ⟨B, -, hb⟩ := h.shift
  let S := Icc (-R) (R+1)
  have hc : IsCompact S := isCompact_Icc
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨D, hd⟩ := hg.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
  have hC0 : 0 ≤ C := by
    have h0 : (0 : ℝ) ∈ S := ⟨by linarith, by linarith⟩
    exact (norm_nonneg _).trans (hC 0 h0)
  have hs (x) (hx : f x ≠ 0) : x ∈ S :=
    ⟨(abs_le.mp (hr _ hx)).1, (abs_le.mp (hr _ hx)).2.trans (by linarith)⟩
  have hbd (x) : ‖g x • f x‖ ≤ C * ‖f x‖ := by
    by_cases hx : f x = 0
    · simp [hx]
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC _ (hs x hx)) (norm_nonneg _)
  apply of_small (M := C*M) (B := C * B + D * ∫ x, ‖f x‖)
    h.hasCompactSupport.smul_left (hg.continuous.aestronglyMeasurable.smul h.aestronglyMeasurable)
    (fun x => (hbd x).trans (mul_le_mul_of_nonneg_left (hm x) hC0))
  rintro t ⟨ht, ht'⟩
  have hi : Integrable (fun x => C * ‖f (x+t) - f x‖) :=
    ((h.integrable.comp_add_right _).sub h.integrable).norm.const_mul _
  have hj := h.integrable.norm.const_mul (↑D * t)
  calc
    _ ≤ ∫ x, C * ‖f (x+t) - f x‖ + (↑D * t) * ‖f x‖ := by
        apply integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hi.add hj)
        refine .of_forall fun x => ?_
        change ‖g (x+t) • f (x+t) - g x • f x‖ ≤ _ + _
        by_cases hx : f x = 0
        · simp only [hx, smul_zero, sub_zero, norm_zero, mul_zero, add_zero]
          exact hbd _
        have hx' : x+t ∈ S := by
          obtain ⟨_, _⟩ := abs_le.mp (hr x hx)
          exact ⟨by linarith, by linarith⟩
        refine (norm_sub_le_norm_sub_add_norm_sub _ (g (x+t) • f x) _).trans ?_
        rw [← smul_sub, ← sub_smul, norm_smul, norm_smul]
        have hgg : ‖g (x+t) - g x‖ ≤ ↑D * t := by
          simpa [abs_of_nonneg ht] using hd.norm_sub_le hx' (hs x hx)
        exact add_le_add (mul_le_mul_of_nonneg_right (hC _ hx') (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hgg (norm_nonneg _))
    _ ≤ _ := by
        rw [integral_add hi hj, integral_const_mul, integral_const_mul]
        specialize hb t
        rw [abs_of_nonneg ht] at hb
        exact (add_le_add (mul_le_mul_of_nonneg_left hb hC0) le_rfl).trans_eq (by ring)

theorem exp_weight [NormedSpace ℝ E] (h : IsCorrInput f) (a : ℝ) :
    IsCorrInput (fun x => Real.exp (a*x) • f x) :=
  h.weight (ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop))

theorem cexp_weight [NormedSpace ℂ E] (h : IsCorrInput f) (a : ℂ) :
    IsCorrInput (fun x => Complex.exp (a*x) • f x) :=
  h.weight (ContDiff.locallyLipschitz (𝕂 := ℝ) (by
    change ContDiff ℝ 1 (fun x => Complex.exp (a * Complex.ofRealCLM x))
    fun_prop))

end OAI.NumberTheory.Langlands.IsCorrInput
