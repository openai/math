module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Cross
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Edges
public import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMixSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Groups.GroupsDense
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PartGap

/-!
# Specialization on tensor cylinders and sectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections

theorem sideAPI : SideAPI where
  lft := Arith.Specialization.sp_lft
  rgt := Arith.Specialization.sp_rgt

theorem crossAPI : CrossAPI where
  left := by
    intro R v _ t ε A B X X' Y h p
    rw [close_iff, close_iff]
    unfold sp
    rw [v.canSpec.sp_lft _ _ _ _ X', v.canSpec.sp_tensor,
      inf_right_comm, ← v.lft_inf,
      v.canSpec.rk_lft_inf_sp _ _ _ _ h, v.canSpec.rk_lft_inf_sp _ _ _ _ h,
      mul_left_comm, mul_le_mul_iff_right₀ p]

theorem proveGroupGapAPI [Arith.HaveCanSpec] [Arith.HaveGroupingKit] : GroupGapAPI where
  split B _ p F _ l u A X Y :=
    ((B.groups_prime F p).dense_spec _ _ (by intro; infer_instance)).gap_sp l u A X Y

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
