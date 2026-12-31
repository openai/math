module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Translate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DeviationMap

/-! # Absolute deviation under horizontal translation -/

public section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct.TranslateLaw

open ArithmeticIntersections Arith

variable {R : Arith} [R.NeutralTensor] {G : Type*} [Group G]
variable {D : R.wires.SubRightAct (TimeGroup G)} {c : Bool}
variable [(D.sub.horiz c).R.Coherent]

local notation "tr" => D.translate c

theorem dAbs (h : D.TranslateLaw c) (z X t) :
    ((tr z).bundle X).dAbs (z.scale * t) = z.scale * X.dAbs t := by
  have k := h.affine z⁻¹
  rw [TimeGroup.scale_inv] at k
  exact (h.affine z).dAbs_eq z.scale_pos (h.rank z) k (h.rank z⁻¹)
    X ((h.seq_inv z).some.c.app X.obj) t

end OAI.NumberTheory.Langlands.WireSys.SubRightAct.TranslateLaw
