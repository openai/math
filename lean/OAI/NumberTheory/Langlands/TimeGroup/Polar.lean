module

public import OAI.NumberTheory.Langlands.TimeGroup
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Polar decomposition of the complex multiplicative group
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TimeGroup

/-- Time is twice log-radius. -/
def polar : ContinuousMulEquiv (TimeGroup Circle) ℂˣ where
  toFun z := Units.mk0 (Real.exp (z.1.toAdd / 2) * (z.2 : ℂ))
    (mul_ne_zero (by exact_mod_cast Real.exp_ne_zero _) z.2.coe_ne_zero)
  invFun w := (.ofAdd (2 * Real.log ‖(w : ℂ)‖),
    ⟨↑w / ‖(w : ℂ)‖, by
      change _ ∈ Metric.sphere (0 : ℂ) 1
      simp⟩)
  map_mul' := by
    intro z w
    apply Units.ext
    simp only [Prod.fst_mul, toAdd_mul, Prod.snd_mul, Circle.coe_mul, Units.val_mk0,
      Units.val_mul, add_div, Real.exp_add, Complex.ofReal_mul]
    ring
  left_inv z := by
    apply Prod.ext
    · simp [-Complex.ofReal_exp, abs_of_pos (Real.exp_pos _),
        show ∀ x : ℝ, 2 * (x / 2) = x by intros; ring]
    · apply Subtype.ext
      simp [-Complex.ofReal_exp, abs_of_pos (Real.exp_pos _)]
  right_inv w := by
    apply Units.ext
    simp [Real.exp_log (norm_pos_iff.mpr w.ne_zero)]
    field_simp
  continuous_toFun := by
    rw [Units.isEmbedding_val₀.continuous_iff]
    simp only [Function.comp_def, Units.val_mk0]
    fun_prop
  continuous_invFun := by
    have h (w : ℂˣ) : ‖(w : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr w.ne_zero
    fun_prop (disch := simp [h])

lemma polar_coe (z) : (polar z : ℂ) = Real.exp (z.1.toAdd / 2) * (z.2 : ℂ) := rfl

lemma polar_symm_time (w) :
    (polar.symm w).1.toAdd = 2 * Real.log ‖(w : ℂ)‖ := rfl

lemma polar_symm_snd (w) :
    ((polar.symm w).2 : ℂ) = ↑w / ‖(w : ℂ)‖ := rfl

lemma norm_polar (z) : ‖(polar z : ℂ)‖ = Real.exp (z.1.toAdd / 2) := by
  simp [polar_coe, -Complex.ofReal_exp, abs_of_pos (Real.exp_pos _)]

lemma time_polar (z) : 2 * Real.log ‖(polar z : ℂ)‖ = z.1.toAdd := by
  rw [norm_polar, Real.log_exp]; ring

end OAI.NumberTheory.Langlands.TimeGroup
