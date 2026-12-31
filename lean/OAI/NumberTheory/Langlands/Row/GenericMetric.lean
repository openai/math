module

public import OAI.NumberTheory.Langlands.ArithGeneric
public import OAI.NumberTheory.Langlands.DiffLaw
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.Probability.Langlands.Call
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Displacement in the generic system

Compare probability displacement with the (total units) law of
the difference of scores.
-/

public section

namespace OAI.NumberTheory.Langlands.Row

open Geometry.Langlands Probability.Langlands

open ArithmeticIntersections _root_.MeasureTheory

variable {R : Arith} [LengthComplete R.G] (A : Row R.B)

theorem diffLaw_toScore (x y : R.generic A) :
    (A.toScore x).diffLaw (A.toScore y) = ENNReal.ofReal A.dim • displacement y x := by
  have : IsFiniteMeasure (ENNReal.ofReal A.dim • displacement y x) :=
    ⟨by
      rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  apply measure_ext_of_callPayoff
  · exact Score.integrable_diffLaw (A.toScore x).l2.l1 (A.toScore y).l2.l1
  · exact (integrable_displacement ..).smul_measure ENNReal.ofReal_ne_top
  intro t
  rw [Score.callPayoff_diffLaw (A.toScore x).l2.l1 (A.toScore y).l2.l1, callPayoff_smul_measure,
    callPayoff_displacement, ENNReal.toReal_ofReal A.dim_pos.le]
  let z := shift y t
  change ((A.toScore x) ⊔ (A.toScore z)).mean - (A.toScore z).mean = _
  rw [← OrderIso.map_sup, mean_toScore, mean_toScore, ← mul_sub, gap_eq]

theorem diffLaw_toScore_of_dim_one (hd : A.dim = 1) (x y : R.generic A) :
    (A.toScore x).diffLaw (A.toScore y) = displacement y x := by
  rw [diffLaw_toScore, hd, ENNReal.ofReal_one, one_smul]

end OAI.NumberTheory.Langlands.Row
