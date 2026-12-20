module
public import OAI.NumberTheory.ShaAV.Seed.Sec
public import OAI.NumberTheory.ShaAV.Metric.Height

/-!
# Height accounting for the section metric
-/

public section

namespace SAV.AV

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits.EC Real

variable [MetricKit] (X : AV) [X.Standard] [X.Algebraic] {x : X}

lemma wFinite_log_meter (n l : ℕ) (hx : X.Rat alg x) :
    WFinite (fun w => log (X.meter n l w x)) := by
  simp only [meter, log_pow]
  exact (X.wFinite_log_weight (X.defined_alg.rat_nsmul n hx)).const_mul _

lemma asum_log_meter (n l : ℕ) (hx : X.Rat alg x) :
    asum (fun w => log (X.meter n l w x)) =
      -(((n ^ 2 * l : ℕ) : ℝ) * X.height x) := by
  simp only [meter, log_pow, asum_const_mul]
  rw [← neg_neg (asum _), ← height, X.height_nsmul n hx, Nat.cast_mul, Nat.cast_pow]
  ring

variable {n l : ℕ} {w : World} {f : X → ℂ} {a : ℝ}

lemma fee_le_exp_iff :
    X.fee n l w f x ≤ exp a ↔ w.v (f x) ≤ exp (a - log (X.meter n l w x)) := by
  rw [exp_sub, exp_log (X.meter_pos ..), le_div_iff₀ (X.meter_pos ..), fee]

lemma exp_le_fee_iff :
    exp a ≤ X.fee n l w f x ↔ exp (a - log (X.meter n l w x)) ≤ w.v (f x) := by
  rw [exp_sub, exp_log (X.meter_pos ..), div_le_iff₀ (X.meter_pos ..), fee]

end SAV.AV
