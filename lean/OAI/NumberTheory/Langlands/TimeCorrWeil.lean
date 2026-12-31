module

public import OAI.NumberTheory.Langlands.IsWeilTest.WeilTestDefs
public import OAI.NumberTheory.Langlands.CorrDecay
public import OAI.Analysis.Langlands.TimeCorrLaplace
public import OAI.NumberTheory.Langlands.TimeCorrBasic

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

open scoped ComplexConjugate

variable {f g : ℝ → ℂ}

lemma IsCorrInput.decay_timeCorr (hf : IsCorrInput f) (hg : IsCorrInput g) (A : ℝ) :
    ∃ C > 0, ∀ z : ℂ, |z.re| ≤ A → ‖laplace (timeCorr f g) z‖ ≤ C / (1 + z.im ^ 2) := by
  obtain ⟨B, hB, hb⟩ := hf.decay A
  obtain ⟨D, hD, hd⟩ := hg.decay A
  refine ⟨B*D, mul_pos hB hD, fun z hz => ?_⟩
  rw [laplace_timeCorr (hf.laplaceIntegrable _) (hg.laplaceIntegrable _),
    norm_mul, Complex.norm_conj]
  refine (mul_le_mul (hb _ (by simpa using hz)) (hd _ hz) (norm_nonneg _) (by positivity)).trans ?_
  rw [div_mul_div_comm, Complex.neg_im, Complex.conj_im, neg_neg, ← sq]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [add_sq, one_pow, sq_abs]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

/-- Time-correlation of two inputs gives an admissible Weil test. -/
theorem isWeilTest_timeCorr (hf : IsCorrInput f) (hg : IsCorrInput g) :
    IsWeilTest (timeCorr f g) where
  continuous := hf.continuous_timeCorr hg
  hasCompactSupport := timeCorr_hasCompactSupport hf.hasCompactSupport hg.hasCompactSupport
  lip := by
    obtain ⟨C, hC, h⟩ := hf.lip_timeCorr hg
    exact ⟨C, hC, fun t => by simpa only [sub_zero] using h t 0⟩
  decay := by
    intro σ
    obtain ⟨C, hC, h⟩ := hf.decay_timeCorr hg |σ|
    exact ⟨C, hC, fun t => by simpa using h (σ + Complex.I*t) (by simp)⟩

end OAI.NumberTheory.Langlands
