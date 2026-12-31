module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.Placement
public import OAI.NumberTheory.Langlands.OrbitsRestrict
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI

/-! # Placements at levels -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
open ArithmeticIntersections Arith WireSys.SubRightAct

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

abbrev upright (L : T.Level) := L.D.realization.toTMap

abbrev tilted (L : T.Level) (z : L.Z) :=
  (L.D.translate false z).toTMap.seq L.upright

def HasPlacements (L : T.Level) : Prop :=
  ∀ z, L.D.Placement z (L.tilted z)

theorem upright_placement [HaveSpectrum] [B.Valid] [T.Valid] (L : T.Level) :
    L.D.Placement 1 L.upright :=
  placement_one L.structured.toWspLaws

theorem hasPlacements [HaveSpectrum] [B.Valid] [T.Valid] [BasedLiftAPI false]
    [BasedUniqueAPI] [BasedTestAPI] [ResolutionAPI false]
    [TowerCompletionAPI] [LevelCoverAPI] (L : T.Level) : L.HasPlacements :=
  placement L.structured.toWspLaws L.scales (L.D.sub.horiz_valid false (by simp))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
