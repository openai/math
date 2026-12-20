module
public import Mathlib.Analysis.SpecialFunctions.Choose

/-!
# Growth from sandwiching by shifted binomial coefficients
-/

public section
set_option autoImplicit false

namespace SAV.NN

open Filter Asymptotics
open scoped Topology

/-- Asymptotic ratio of a shifted binomial coefficient to a shifted power. -/
theorem tendsto_shift_choose (a b g : ℕ) :
    Tendsto (fun n : ℕ => ((n + a).choose g : ℝ) / (↑(n + b) : ℝ) ^ g) atTop
      (𝓝 (1 / (g.factorial : ℝ))) := by
  apply (((isEquivalent_choose g).comp_tendsto (tendsto_add_atTop_nat a)).div
    (IsEquivalent.refl (u := fun n => (↑(n + b) : ℝ) ^ g))).symm.tendsto_nhds
  have h : Tendsto (fun n : ℕ => (↑(n + a) : ℝ) / (↑(n + b) : ℝ)) atTop (𝓝 1) := by
    simpa [add_comm] using tendsto_add_mul_div_add_mul_atTop_nhds
      (a : ℝ) (b : ℝ) 1 one_ne_zero
  rw [← one_pow g (M := ℝ)]
  refine ((h.pow g).div_const _).congr (fun n => ?_)
  simp only [div_pow, Pi.div_apply, Function.comp_apply]
  exact div_right_comm _ _ _

/-- Asymptotics of a sequence trapped between multiples of binomial coefficients
up to shifts. -/
theorem tendsto_of_choose_bounds (f : ℕ → ℕ) (e g c : ℕ)
    (hl : ∀ n, e * (n + g).choose g ≤ f (n + c))
    (hu : ∀ n, f n ≤ e * (n + c + g).choose g)
    (a b : ℕ) :
    Tendsto (fun n : ℕ => (f (n + a) : ℝ) / (↑(n + b) : ℝ) ^ g) atTop
      (𝓝 ((e : ℝ) / g.factorial)) := by
  rw [← mul_one_div (e : ℝ) (g.factorial : ℝ)]
  apply (tendsto_add_atTop_iff_nat c).mp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((tendsto_shift_choose (a + g) (c + b) g).const_mul _)
    ((tendsto_shift_choose (c + a + c + g) (c + b) g).const_mul _) ?_ ?_
  · intro n
    dsimp only
    rw [← mul_div_assoc, ← Nat.add_assoc n c b]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Nat.add_assoc, Nat.add_right_comm n c a]
    exact_mod_cast hl (n + a)
  · intro n
    dsimp only
    rw [← mul_div_assoc, ← Nat.add_assoc n c b]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    simp only [← Nat.add_assoc]
    exact_mod_cast hu (n + c + a)

end SAV.NN
