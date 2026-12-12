module

public import OAI.NumberTheory.Vojta.Unbounded.Transfer.JacobianInequalities
public import OAI.NumberTheory.Transcendence.Arith.Gauge.NF
import OAI.NumberTheory.Transcendence.Exponential.RR.FieldSpanningCost

/-!
# Absorbing field losses at any positive rate
-/

open Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Exponential.RR.K Real Module

namespace OAI.NumberTheory.Vojta.Unbounded

public theorem fieldLoss_le_cost (F : Type) [Field F] [NumberField F]
    {r : ℝ} (hr : 0 < r) :
    Gauge.fieldLoss F ≤ (164 + r⁻¹) * cost r F := by
  apply (SpanCost.fieldLoss_le F).trans
  rw [cost, normalizedLogDiscriminant, log_abs, ← SpanCost.log_rootDiscr]
  have h := log_nonneg (SpanCost.root_one_le F)
  have d : 1 ≤ (finrank ℚ F : ℝ) := by exact_mod_cast finrank_pos
  have p := one_le_rpow d hr.le
  have ri := inv_nonneg.mpr hr.le
  have dp := log_le_rpow_div (Nat.cast_nonneg (α := ℝ) (finrank ℚ F)) hr
  rw [div_eq_mul_inv] at dp
  nlinarith [mul_nonneg ri (mul_nonneg (zero_le_one.trans p) h)]

public theorem NegligibleFieldCost.fieldLoss {ι : Type} {u : Ultrafilter ι} {H : ι → ℝ} {F : ι → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] (hc : NegligibleFieldCost u H F)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in u, Gauge.fieldLoss (F i) ≤ ε * H i := by
  obtain ⟨r, hr, h⟩ := hc
  filter_upwards [h (fun r => (164 + r⁻¹) / ε)] with i hi
  refine (fieldLoss_le_cost (F i) (hr i)).trans ?_
  rw [← div_le_iff₀' hε, mul_div_right_comm]
  exact hi

end OAI.NumberTheory.Vojta.Unbounded
