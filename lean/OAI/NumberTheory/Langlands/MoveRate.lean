module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Translate
public import OAI.NumberTheory.Langlands.RenewalTwist
import OAI.NumberTheory.Langlands.TwistPrice
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fiber

/-! # Twist and move rates -/

public section

namespace OAI.NumberTheory.Langlands
open ArithmeticIntersections Arith

theorem ED.Mix.rate_bundle {R S : Arith} {m : AddMap R S} {a b : ℝ}
    (h : m.Affine a b) (X : R.Bundle) :
    (m.bundle X).deg = a * X.deg + b * X.rank := by
  rw [X.rank_eq_rk]; exact h X.obj

namespace WireSys.SubRightAct

open ED.Mix

variable {R : Arith} [R.NeutralTensor] {G : Type} [Group G]
  {D : R.wires.SubRightAct (TimeGroup G)} {close : Bool}
  (law : D.TranslateLaw close) (v : Place R) (c : ℝ) (z : TimeGroup G)

include law

theorem TranslateLaw.moved_rank (X) :
    R.rank ((D.moved close v c z).g X) = (D.sub.horiz close).R.rank X :=
  (D.twist_rank close v (z.scale * c) _).trans (law.rank z X)

theorem TranslateLaw.moved_deg (X : (D.sub.horiz close).R.Bundle) :
    ((D.moved close v c z).bundle X).deg = z.scale * (X.deg + c * X.rank) := by
  have hr : ((D.translate close z).bundle X).rank = X.rank := law.rank _ _
  rw [moved, AddMap.seq_bundle, rate_bundle (D.twist_affine _ _ _),
    rate_bundle (law.affine z), hr]
  ring

end WireSys.SubRightAct
end OAI.NumberTheory.Langlands
