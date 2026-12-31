module

public import OAI.NumberTheory.Langlands.OC.Small
import OAI.NumberTheory.Langlands.OC.SmallBasic

/-!
# Log-scale rounding in a fixed finite local extension
-/

public section

namespace OAI.NumberTheory.Langlands.OC

open Filter

structure Rounding (p : ℕ) [Fact p.Prime] where
  val : ℝ → QpBar p
  error : ℝ
  fixed : ∀ᶠ E in stages p, ∀ x, val x ∈ E
  ne_zero : ∀ x, val x ≠ 0
  bound : ∀ x, ‖val x‖ ≤ Real.exp x
  bound_inv : ∀ x, ‖(val x)⁻¹‖ ≤ Real.exp (-(x - error))

variable (p : ℕ) [Fact p.Prime]

theorem nonempty_rounding : Nonempty (Rounding p) := by
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm (QpBar p)
  have ha' := (zero_lt_one.trans ha)
  have ha0 := norm_pos_iff.mp ha'
  choose n lo hi using fun x => exists_mem_Ico_zpow (Real.exp_pos x) ha
  constructor
  refine ⟨fun x => a ^ n x, ‖a‖, ?_, fun _ => zpow_ne_zero _ ha0, ?_, ?_⟩
  · filter_upwards [stages_eventually_mem p a] with E hE x
    exact E.pow_mem hE _
  · intro x
    simpa only [norm_zpow] using lo x
  · intro x
    have h := hi x
    rw [zpow_add₀ ha'.ne', zpow_one] at h
    rw [norm_inv, norm_zpow, Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ?_
    rw [Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
    exact h.le.trans (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (zpow_pos ha' _).le)

noncomputable def rounding : Rounding p := Classical.choice (nonempty_rounding p)

end OAI.NumberTheory.Langlands.OC
