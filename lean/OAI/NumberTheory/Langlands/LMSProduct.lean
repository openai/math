module

public import OAI.NumberTheory.Langlands.LMS.Defs
public import OAI.NumberTheory.Langlands.Row.RowDim
public import OAI.NumberTheory.Langlands.Weight.BTWeight
public import OAI.NumberTheory.Langlands.ProductRoom
public import Mathlib.MeasureTheory.Group.Convolution
public import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.Geometry.Langlands.RelativeDisplacement

/-!
# Mixed rectangles in local metric systems

For a passive prism in a system with displacement convolution,
and an arbitrary active window element: the two cylinders (active
and passive) intersect with the expected product rank. More precisely,
the passive cylinder here is on a prism rectangle (not an arbitrary
window element).

The `even_iff` version in terms of a gap is also helpful when integrating
systems with convolution.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands


open MeasureTheory

namespace LMS

variable {C : Ac} [Tensor C] [Rows C] {t : Bool} (S : LMS C t)

/-- Tensor of system points as an external product, in total units. -/
def product (A B : Row C) : BT.Product
    (Weight A.dimPos (S A)) (Weight B.dimPos (S B))
    (Weight (A * B).dimPos (S (A * B))) where
  mul x y := ⟨S.mul x.val y.val⟩
  sup_mul _ _ _ := Weight.ext (S.mul_sup_left ..)
  mul_sup _ _ _ := Weight.ext (S.mul_sup_right ..)
  inf_mul _ _ _ := Weight.ext (S.mul_inf_left ..)
  mul_inf _ _ _ := Weight.ext (S.mul_inf_right ..)
  shift_mul _ _ _ := Weight.ext (S.shift_mul ..)
  mul_shift _ _ _ := Weight.ext (S.mul_shift ..)
  rank_mul _ _ _ := by simp [S.rk_mul]; ring
  mul_rank _ _ _ := by simp [S.rk_mul]; ring
  mass_eq := by simp

theorem product_mul_zero (A B : Row C) : (S.product A B).mul 0 0 = 0 :=
  Weight.ext (S.mul_zero_zero ..)

end LMS



namespace Weight

open Geometry.Langlands Probability.Langlands

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {c : PosReal}

/-- Rescaling mass rescales displacement. -/
theorem rescaled_displacement (x y : Weight c X) :
    displacement x y = ENNReal.ofReal c • displacement x.val y.val := by
  have : IsFiniteMeasure (ENNReal.ofReal c • displacement x.val y.val) :=
    ⟨by rw [Measure.smul_apply]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (measure_lt_top _ _)⟩
  refine displacement_eq x y ((integrable_displacement ..).smul_measure ENNReal.ofReal_ne_top)
    fun s => ?_
  rw [callPayoff, integral_smul_measure, ENNReal.toReal_ofReal c.property.le,
    smul_eq_mul, integral_max_displacement, gap_eq_mul, val_shift]

end Weight

namespace LMS

variable {C : Ac} [Tensor C] [Rows C] {t : Bool} (S : LMS C t)
  {A B : Row C}

/-- System convolution gives displacement convolution in total units. -/
theorem convolves
    (h : ∀ (x x' : S A) (y y' : S B),
      displacement (S.mul x y) (S.mul x' y') = displacement x x' ∗ displacement y y') :
    (S.product A B).Convolves := by
  intro x x' y y'
  rw [Weight.rescaled_displacement, Weight.rescaled_displacement (x := x),
    Weight.rescaled_displacement (x := y)]
  rw [Row.coe_dimPos, Row.coe_dimPos, Row.coe_dimPos]
  change _ • displacement (S.mul _ _) (S.mul _ _) = _
  rw [Measure.conv_smul_left, Measure.conv_comm, Measure.conv_smul_left,
    Measure.conv_comm, h, Row.dim_mul, ENNReal.ofReal_mul A.dim_pos.le, mul_smul]

theorem even
    (h : ∀ (x x' : S A) (y y' : S B),
      displacement (S.mul x y) (S.mul x' y') = displacement x x' ∗ displacement y y')
    (x : Weight A.dimPos (S A)) {y : Weight B.dimPos (S B)}
    {L : Type*} [CompleteLattice L] [Ranked L] (Q : Prism L y) :
    (S.product A B).Even x Q :=
  (S.convolves h).even x Q

end LMS

end OAI.NumberTheory.Langlands
