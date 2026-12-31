module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI
public import OAI.NumberTheory.Langlands.CocycleBasic

/-! Auxiliary ambient simultaneous splitting API at Lie levels; see ContinuationClosure. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections
open scoped Ac

/-- All Lie-level cocycles split in ambient, without any level guarantee on the splitter. -/
class LevelSplitAPI : Prop where
  splits (B : Base) [B.Valid] [B.R.NeutralTensor]
    {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H] [IsCompactLie H]
    (m : PrimeMotion B.P H) :
    m.IsLevel →
    ∀ {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
      {X : B.R.N} {p : m.D.sub.sys.Label (X ⊗ₒ X) G},
      m.D.sub.sys.IsCocycle X p →
      B.R.wires.CanSplit X (m.D.sub.incl.label p)

end OAI.NumberTheory.Langlands.FundamentalCurve
