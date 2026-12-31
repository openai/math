module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Perfect
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.MaskRank
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveTapeAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkCapacity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Perfect diagonal loss observations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    (A : T.Atlas) [A.Valid] {e : T.Active y}
    [A.Unit] [e.Valid] [LookAPI] [ActiveTapeAPI]
    [B.Valid] [T.Valid] [SecondCountableTopology T.K]

attribute [local instance] sideFin

theorem perfect_mask {d : e.Diagonal} [d.Good] {v} (hd : d.Hinged v)
    {w : ℝ} (hw : 0 < w) (f : Paint T y) (X : B.R.N) :
    Perfect A e v hw ((e.F.bundle X).dark (pigment d (fun i => hinge v (f i))))
      ((T.prod J).ten.cyl X (mask A hw.le f)) where
  look := (looks A e v hw).mask hd f X
  pays := by
    refine (e.R.chi_le_capacity ..).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left (mask_capacity A hw.le d f X) (scale_pos v).le))
    have g : cost (fun i => hinge v (f i)) = scale v * cost f := by
      simp [cost,mass_hinge,Finset.mul_sum]
    simp only [Bundle.capacity_dark _ (pigment_le d _), (e.neutral_bundle X).obj.capacity,
      deg_pigment,g]
    rw [mul_comm w, ← mul_neg, ← mul_add, ← mul_assoc,
      mul_max_of_nonneg _ _ (scale_pos v).le, mul_zero]

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
