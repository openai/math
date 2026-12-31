module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OAI.NumberTheory.Langlands.ScoreLaw
import OAI.NumberTheory.Langlands.Score.Bounds
import OAI.NumberTheory.Langlands.Score.RankedLaw
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Layer cake of bounded scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Score

open MeasureTheory Set

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {x : Score L}

theorem layer {c} (h : x.InRange 0 c) :
    x.mean = ∫ t in Ioc 0 c, rk (x.ge t) := by
  have i : Integrable (fun t => t) x.law :=
    (show x.Bounded from ⟨_,_,h⟩).l2.l1
  refine (i.integral_eq_integral_Ioc_meas_le (ae_ge_iff.mpr h.1) (ae_le_iff.mpr h.2)).trans ?_
  simp_rw [← law_real_Ici]
  rfl

theorem mean_linear_unit (h : x.InRange 0 1) (a b : ℝ)
    (hg : ∀ t ∈ Ioc (0:ℝ) 1, rk (x.ge t) = a - b*t) :
    x.mean = rk (x.ge (1/2)) := by
  rw [layer h, setIntegral_congr_fun measurableSet_Ioc hg, hg _ (by constructor <;> norm_num)]
  have i : Continuous (fun t => b*t) := by fun_prop
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable ..)
      (i.intervalIntegrable ..),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id, smul_eq_mul]
  ring

end OAI.NumberTheory.Langlands.Score
