module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Budget

/-!
# Delta in terms of overall costs

As in `eta_summable`, `delta_eq_add`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.GrowthBudget

open Arith
open scoped BigOperators

variable {J K : Type} [Field K] [NumberField K] {e : J → ℕ+}
variable (s : GrowthBudget K e)

def offset : ℝ := ∑' v, 𝔼 σ, s.b v σ
def slope (j : J) : ℝ := ∑' v, 𝔼 σ, s.h v σ j

theorem offset_nonneg : 0 ≤ s.offset :=
  tsum_nonneg fun _ => Finset.expect_nonneg fun _ _ => s.b_nonneg ..

theorem slope_nonneg (j : J) : 0 ≤ s.slope j :=
  tsum_nonneg fun _ => Finset.expect_nonneg fun _ _ => s.h_nonneg ..

theorem delta_eq [Fintype J] (lam R : ℝ) (S : J → ℝ) :
    s.delta lam R S = lam * s.offset / R + ∑ j, (s.slope j + 1) / S j := by
  unfold delta eta offset slope
  simp only [Finset.expect_add_distrib, Finset.expect_sum_comm, ← Finset.expect_div,
    ← Finset.mul_expect, Finset.expect_const Finset.univ_nonempty]
  exact (((s.b_summable.hasSum.mul_left lam).div_const R).add (hasSum_sum fun j _ =>
    ((s.h_summable j).hasSum.add (hasSum_ite_eq _ _)).div_const (S j))).tsum_eq

end OAI.NumberTheory.Transcendence.VolumeComparison.Puiseux.GrowthBudget
