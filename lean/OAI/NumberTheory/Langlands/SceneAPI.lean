module

public import OAI.NumberTheory.Langlands.FundamentalCurve.BeamScene
public import OAI.NumberTheory.Langlands.Rigid

/-! Beam scene at every level. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

class SceneAPI : Prop where
  stage {B : Base} [B.Valid] [B.R.Ambient] {G : Type} [Group G] [TopologicalSpace G]
      [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G} :
    m.IsLevel → ∃ (L : ℝ) (t : Tape B.P L) (l : t.Label G), BeamScene l m

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel.staged [SceneAPI] {B : Base} [B.Valid] [B.R.Ambient]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G] {m : PrimeMotion B.P G} (h : m.IsLevel) : m.Staged :=
  let ⟨_, _, _, w⟩ := SceneAPI.stage h; ⟨_, _, _, w.toOrbitScene⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
