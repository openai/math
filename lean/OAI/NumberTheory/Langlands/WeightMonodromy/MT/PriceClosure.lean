module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Splits
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Cost.APIProof
import OAI.NumberTheory.Langlands.EN.Grade
import OAI.NumberTheory.Langlands.EN.HeatOps
import OAI.NumberTheory.Langlands.EN.EmitterClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.MeterClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.JoinClosure

/-! # Ideal meter pricing closure -/

public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN

theorem costBridge (G : Geo finiteKit) : CostBridge G where
  grade_tens := EN.grade_tens
  grade_lon := lon_grade
  grade_dist := dist_grade_sq_le
  heat_bill p x _ _ ht hd := by
    rw [← heat_at_zero _ p ht, bill, cost, lon_heat _ _ ht, lon_heat _ _ ht,
      lon_zero, zero_add, add_sub_cancel_right]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg (dist_heat_le ..) _) hd)
  heat_sees p _ _ _ _ _ _ h := h.emit.heat_left p _
  heat_warms p _ _ ht _ _ f h := by
    rw [Sees, Em.state_translate]
    exact h.emit.heat_warm p (fun _ _ e => congrArg f e) ht

attribute [local instance] costBridge finiteAPI tapAPI shadeJoinAPI emCoreTheorem

variable (B : Bank) [B.OK]

theorem transportAPI : TransportAPI B := Cost.transport

theorem priceAPI : PriceAPI B := Cost.api

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
