module

public import OAI.NumberTheory.ShaAV.MX.Eval.Budget

/-!
# Global cost calculations

The product formula gives the exact average of log-proximity: the height
downstairs plus a constant. Here we separate this bookkeeping from properties
of the metric, such as height quadraticity, used when applying the estimates.
-/

@[expose] public section
noncomputable section

namespace SAV.MX

open OAI.NumberTheory.ShaFiniteness Real

def mass (s : Slack) : ℝ :=
  asum (fun w => log (s w))

lemma mass_nonneg (s : Slack) : 0 ≤ mass s :=
  asum_nonneg s.wFinite_log (fun w => log_nonneg (s.one_le w))

/-- Uniform constant for summed costs. -/
def rateConst (X : AV) (s : Slack) (e : ℕ) : ℝ :=
  (e + 4) * (mass s + 3 * mass (baseSlack X) + 1)

lemma rateConst_nonneg (X : AV) (s : Slack) (e : ℕ) : 0 ≤ rateConst X s e := by
  have := mass_nonneg s
  have := mass_nonneg (baseSlack X)
  unfold rateConst
  positivity

variable [MetricKit] {X : AV} [X.Standard] [X.Algebraic]
  {b : X.ι → ℂ} {y : X}

private lemma proximity_log (h : b ⬝ᵥ X.coord y ≠ 0) (w) :
    log (proximity X b y w) = 3 * log (baseSlack X w) - log (X.weight w y) -
      log (w.v (b ⬝ᵥ X.coord y)) := by
  have h₁ := (X.weight_pos w y).ne'
  have h₂ := (w.v.pos h).ne'
  rw [proximity, log_div (pow_ne_zero _ ((baseSlack X).pos w).ne')
    (mul_ne_zero h₁ h₂), log_pow, log_mul h₁ h₂, ← sub_sub]
  norm_num

lemma proximity_asum (h : b ⬝ᵥ X.coord y ≠ 0) (ha : b ⬝ᵥ X.coord y ∈ alg) :
    asum (fun w => log (proximity X b y w)) =
      3 * mass (baseSlack X) + X.height y := by
  rw [asum_congr (proximity_log h), asum_sub, asum_sub, asum_const_mul,
    asum_log_v ha, sub_zero]
  rfl

omit [MetricKit] in
private lemma cost_le (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t) (l : ℕ) :
    ((l : ℝ) + 1) * a + (3 * b + t) ≤ (a + 3 * b + 1) * (l + 1 + t : ℝ) := by
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma evalRate_asum (h : b ⬝ᵥ X.coord y ≠ 0) (ha : b ⬝ᵥ X.coord y ∈ alg)
    (hf : WFinite (fun w => log (X.weight w y))) (hy : 0 ≤ X.height y)
    (s : Slack) (l e : ℕ) :
    let f := fun w => ((e : ℝ) + 4) * log (evalRate s l w (proximity X b y w))
    WFinite f ∧ asum f ≤ rateConst X s e * (l + 1 + X.height y) := by
  have hp : WFinite (fun w => log (proximity X b y w)) :=
    ((((baseSlack X).wFinite_log.const_mul 3).sub hf).sub (.log_v ha)).congr
      fun w => (proximity_log h w).symm
  have hr : (fun w => log (evalRate s l w (proximity X b y w))) =
      fun w => ((l : ℝ) + 1) * log (s w) + log (proximity X b y w) := by
    funext w
    have ne : proximity X b y w ≠ 0 := by
      unfold proximity
      exact div_ne_zero (pow_ne_zero _ ((baseSlack X).pos w).ne')
        (mul_ne_zero (X.weight_pos w y).ne' (w.v.pos h).ne')
    rw [evalRate, log_mul (pow_ne_zero _ (s.pos w).ne') ne, log_pow, Nat.cast_add, Nat.cast_one]
  constructor
  · refine WFinite.const_mul ?_ _
    rw [hr]
    exact (s.wFinite_log.const_mul _).add hp
  · rw [asum_const_mul, hr, asum_add, asum_const_mul, proximity_asum h ha,
      rateConst, mul_assoc ((e : ℝ) + 4)]
    exact mul_le_mul_of_nonneg_left
      (cost_le _ _ _ (mass_nonneg _) (mass_nonneg _) hy l) (by positivity)

end SAV.MX
