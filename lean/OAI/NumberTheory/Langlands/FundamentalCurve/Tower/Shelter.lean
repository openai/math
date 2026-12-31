module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat.Safe
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalLemmas
import OAI.NumberTheory.Langlands.FundamentalCurve.FarCrossing

/-!
Erosion gives ordered bars in the specialized packet.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]

namespace CompactPt

omit [SecondCountableTopology T.K] in
theorem overlap_glass [RankQuotients.{0}] {L : T.Level}
    [L.CompactLaws] [L.CompactReadLaws] (χ : L.CompactPt) (d : ℝ)
    {X : B.R.N} (p q : L.unary.pred X) :
    χ.eval.overlap (B.compact χ.label).canSpec d (B.R.ofN X)
      (L.D.sub.incl p) (L.D.sub.incl q) =
    gap ⊤ ((χ.glass d).sp p ⊔ (χ.glass d).sp q) :=
  χ.eval.overlap_eq _ _ _ _ _

end CompactPt
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat

open Level TimeGroup _root_.Filter _root_.Topology ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]

variable [B.Valid] [HaveLevelContact] [HaveUnaryTape] [RankQuotients.{0}]
  [(roof T).CompactReadLaws]

theorem Link.shelters {b : Boat T} {γ} (l : b.Link γ) : b.Shelters := by
  intro H U K h k guard hv
  have hH : H.toProfile.mass ≤ b.width := Pattern.mass_mono h.2
  have hK : K.toProfile.mass ≤ b.width := Pattern.mass_mono k.2
  have law := (roof T).overlapLaw b.atlas.isTape b.χ.label b.χ.eval
  rw [b.χ.compactPt_eval] at law
  have cost := law.erode guard.erodes hH hK b.pos.le hv
  rw [b.atlas.mult, one_mul] at cost
  let o := b.χ.glass b.v
  have val : gap ⊤ (o.sp (b.bar H) ⊔ o.sp (b.bar K)) = b.v * gap ⊤ (b.bar H) := by
    rw [l.codim h, ← b.χ.overlap_glass]
    rw [bar, bar, b.atlas.isTape.onWires.incl_kernel, b.atlas.isTape.onWires.incl_kernel]
    exact cost
  apply sup_eq_left.mp
  symm
  refine eq_of_le_of_rk_ge le_sup_left ?_
  have scale : b.v = o.scale := (max_eq_left b.pos.le).symm
  replace val := val.trans (congrArg (· * _) scale)
  rw [gap, top_inf_eq, gap, top_inf_eq, mul_sub, ← o.rk_top, ← o.rk_sp] at val
  exact (sub_right_inj.mp val).le

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat
