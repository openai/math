module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.SoundDown
public import OAI.NumberTheory.Langlands.TowerSpectrum

/-! Key clarity claim at Lie levels. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

/-- At Lie level, all nongeneric points give answers in starting neutrals. -/
public class LieClarity : Prop where
  rings {B : Base} [B.Valid] [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {m : PrimeMotion B.P G}
    (level : m.IsLevel) (sep : m.D.Separated) (x : m.D.Pt) :
    WireClass.all.Rings m.D.sub x.toPoint

end OAI.NumberTheory.Langlands.FundamentalCurve
