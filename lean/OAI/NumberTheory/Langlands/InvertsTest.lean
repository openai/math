module

public import OAI.NumberTheory.Langlands.Inverts
public import OAI.Analysis.Langlands.AngularSchwartzTransform

/-!
# Inversion applies to Schwartz tests
-/

@[expose] public section

open Complex MeasureTheory Filter
open scoped Real SchwartzMap ContDiff

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

lemma schwartz_integrable_log (g : 𝓢(ℝ, ℂ)) :
    Integrable (fun t ↦ ‖g t‖ * Real.log (2 + |t|)) := by
  have hm : Measurable (fun t : ℝ ↦ ‖g t‖ * Real.log (2 + |t|)) := by fun_prop
  refine (g.integrable.norm.add (g.integrable_pow_mul volume 1)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun t ↦ ?_)
  have : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Pi.add_apply, pow_one, Real.norm_eq_abs]
  nlinarith [norm_nonneg (g t), Real.log_le_sub_one_of_pos (show 0 < 2 + |t| by positivity)]

lemma inverts_schwartz (f : 𝓢(ℝ, ℂ)) : Inverts f (angFT f) :=
  inverts_angFT f.integrable f.continuous
    (by simpa only [angFTCLM_apply] using schwartz_integrable_log (angFTCLM f))

lemma inverts_test {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Inverts f (angFT f) :=
  inverts_schwartz (hc.toSchwartzMap hf)

end OAI.NumberTheory.Langlands
