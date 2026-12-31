module

public import OAI.NumberTheory.Langlands.LatticeModifications.J.Factor
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.MeasureTheory.Langlands.RelativeIndex

/-! Haar measure at marker precision. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg

open _root_.OAI.MeasureTheory
open _root_.MeasureTheory AG J

theorem peg_weight (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p]
    [PerfectRing k p] (n : ℕ) {E : Type} [Finite E] (σ : Equiv.Perm E)
    (t : ℕ) :
    (haar p k n σ).real (congruence p k n σ t) =
      ((levelIndex p k n σ t : ℚ)⁻¹ : ℚ) := by
  have := J.allValid
  have h := Langlands.relIndex_mul_measure congruence_le_unit
    (isCO_congruence p k n σ t).isOpen.measurableSet Valid.co.isOpen.measurableSet
    (levelIndex_ne p k n σ t) (haar p k n σ)
  rw [Valid.one] at h
  push_cast
  apply eq_inv_of_mul_eq_one_right
  simpa [Measure.real, levelIndex, mul_comm] using congrArg ENNReal.toReal h

end OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
