module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.ContactDefs
public import Mathlib.Order.Filter.AtTopBot.Basic
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Contact

/-!
# Mixed-width velocity cost

In P5 detection we price a grid at a large multiple of each of
two (possibly different) ample rays. Grid observations have widths scaled
by fixed positive factors in a finite format. This lemma turns the inequalities

  value ≤ fixedBudget × N^{-2m} × ∑ ctRR(N * (a X + b Y))

into the bound by κ times the sum of lenRR(a X + b Y).
No arithmetic chamber assumptions are needed here.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ClockData
open Filter

variable {Leg : Type} [Fintype Leg] (c : ClockData Leg)
  (r : Leg → ℝ) {x y : c.Jump → ℝ}

variable {ι : Type} [Fintype ι] (a b : ι → ℝ) {w : c.Panel → ℝ}

lemma ctRR_launch_sum
    (he : Even (∑ i, c.dim (.inl i))) (hw : ∀ i, 0 < w i)
    {v L : ℝ}
    (hu : ∀ᶠ n : ℕ in atTop,
      v ≤ L / (n : ℝ)^c.totalDim * ∑ i : ι, c.ctRR r w ((n:ℝ) • (a i • x + b i • y)) 1) :
    v ≤ L * c.kappa r w * ∑ i, c.lenRR r (a i • x + b i • y) := by
  let z i := a i • x + b i • y
  have h : v ≤ L * ∑ i, c.ctRed r w (z i) 0 := by
    have tend := tendsto_natCast_atTop_atTop (R := ℝ)
    refine ge_of_tendsto (tendsto_const_nhds.mul
      (tendsto_finsetSum _ fun i _ => c.tendsto_ctRed tendsto_const_nhds tendsto_const_nhds
        tendsto_const_nhds tend.inv_tendsto_atTop (fun i => (hw i).ne'))) ?_
    filter_upwards [hu, eventually_gt_atTop 0] with n hv hn
    refine le_trans hv (le_of_eq ?_)
    have hn' : (n:ℝ) ≠ 0 := by positivity
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e := c.ctRed_smul r (n:ℝ) w (z i) (n:ℝ)⁻¹
    rw [mul_inv_cancel₀ hn'] at e
    rw [ctRR_factor,one_pow,one_mul,e]
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hn')]
    rfl
  simp only [c.ctRed_zero_real he] at h
  rw [mul_assoc, Finset.mul_sum (a := c.kappa r w)]
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications.ClockData
