module

public import OAI.NumberTheory.Langlands.Cover
public import OAI.NumberTheory.Langlands.WireSys.MetricClosure
public import OAI.NumberTheory.Langlands.RankedInterval
public import OAI.MeasureTheory.Langlands.HaarProb
public import OAI.NumberTheory.Langlands.CompactBasic
public import OAI.NumberTheory.Langlands.Valid

/-!
# Horizontal covers: literal interval-label condition

`IsCover` uses whole-wire labels on mass-one wires. For valid bases
the witness theorem justifies this: even faithfulness suffices for
finding such a label.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open MeasureTheory.Langlands

open ArithmeticIntersections

variable (B : Base) [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G]
    (D : B.R.wires.SubRightAct (TimeGroup G))

/-- Cover conditions apart from label. -/
structure CoverLaws : Prop where
  closed : D.sub.MetricClosed
  continuous : D.IsContinuous
  fix : D.fiber.fix Set.univ = B.D.sub
  extends_scalar : B.D.comp TimeGroup.scalar.toMonoidHom ≤ D
  scales : D.ScalesDegree
  dense : D.sub.CodesDense

/-- Cover conditions, using faithfulness of the compact action as
the last requirement. -/
def FaithfulCover : Prop :=
  CoverLaws B D ∧ Function.Injective D.fiber.action.act

variable [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]

/-- Cover conditions as in Paper 2 `fc:lev:cover`. -/
structure IntervalCover : Prop extends CoverLaws B D where
  interval : ∃ (X : B.R.N) (a b : B.R.wires.pred X) (h : a < b)
      (m : Meter (RankIcc h.le) G),
    B.D.sub.mem a ∧ B.D.sub.mem b ∧ m.law = haarProb G ∧
    (∀ E, MeasurableSet E → D.sub.mem (m.cell E).val) ∧
    ∀ g E, MeasurableSet E →
      D.fiber.eval g (m.cell E).val = (m.cell ((· * g⁻¹) ⁻¹' E)).val

class CoverCriterionAPI : Prop where
  iff (B : Base) [B.Valid] [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G] (D : B.R.wires.SubRightAct (TimeGroup G)) :
    (IsCover B D ↔ IntervalCover B D) ∧ (IsCover B D ↔ FaithfulCover B D)

end OAI.NumberTheory.Langlands.FundamentalCurve
