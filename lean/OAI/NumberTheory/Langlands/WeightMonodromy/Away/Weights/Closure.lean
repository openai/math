module

public import OAI.NumberTheory.Langlands.AwayWeightsPurity
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Cyclo
import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.FrontClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Mid
import OAI.NumberTheory.Langlands.WeightMonodromy.RecognitionClosure
import OAI.NumberTheory.Langlands.PNT.ClosureDensity
import OAI.ArithmeticGeometry.Langlands.Sen.CycloUpperClosure

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

open ArithmeticGeometry.Langlands

theorem weight : WeightTheorem := by
  let := PNT.frobeniusDensity
  let := recognitionTheorem
  suffices FRep.WeightCyclo from mid Frequency.monicR
  apply weightCyclo
  intro p hp
  have ht : ‖(p : ℚ_[p])‖ < 1 := by apply Padic.norm_p_lt_one
  rw [← AbsGal.upper_zero]
  let := Sen.cycloUpperAPI
  rw [Sen.CycloUpperAPI.mem]
  refine ⟨?_, by simpa using ht.le⟩
  have hn : ‖(-1 : ℚ_[p])‖ = 1 := by simp
  exact (Padic.norm_eq_of_norm_add_lt_right (by simpa using ht)).trans hn

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
