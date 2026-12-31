module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat.Glow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Chime
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Ringing.Peal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat.Quote
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Shelter
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat.Link
public import OAI.NumberTheory.Langlands.FundamentalCurve.Berth.Invert
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI

/-!
Assembly: propagation at the full stage.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak

open Level TimeGroup _root_.Filter _root_.Topology ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
open Berth

variable [B.Valid] [HaveRestoration] [LevelSampleAPI] [T.ProductLaws]
  [HaveAtlas] [HaveSpectrum] [HaveCompactArc] [HaveMixed] [HaveUnaryGerm] [HaveAxisUnary]
  [(roof T).CoreScores] [(roof T).Day] [(roof T).MillLaws]
  [(roof T).ground.Geometry] [(roof T).ground.LambdaRules]
  [Pattern.CylRules (roof T).ground.K] [(roof T).denoms.Laws]
  [(roof T).wires.LongView] [(roof T).ground.CalibrationRules]
  [(roof T).ground.Top] [(roof T).arena.Top]

theorem dawn (d : (roof T).FarChoices) (g : ReturnGerm B.P) :
    (roof T).denoms.Horizon (d.ultra g) := by
  have escape : (d.ultra g).toFilter ≤ Ground.Far.escape (roof T).ground :=
    map_le_iff_le_comap.mp (d.escapes g)
  have tf : false ≠ true := by decide
  have r := ringing T d g
  apply Stock.horizon (j := (roof T).house) _ (fun h => ((roof T).isDenominator h).profile)
    (r.short (T.diagLaws tf) escape)
  obtain ⟨a, ha, hu⟩ := HaveAtlas.valid T
  intro P hp χ v pos
  let b : Boat T := ⟨a, ha, hu, P, hp, χ, v, pos⟩
  obtain ⟨l⟩ := b.linked (a.diagArcLaws tf) (a.axisUnary _) r
  exact ⟨_, l.valid b.safe (l.quoted escape) l.shelters⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak
