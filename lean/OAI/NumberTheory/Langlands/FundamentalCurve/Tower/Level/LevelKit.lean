module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.GroundTop
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.GameLevelAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Kit.Growth

/-! Kit of a level. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open Pairing

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  [SecondCountableTopology T.K] (L : T.Level) (H : Harmonic L.ground.K)

abbrev kit : Kit B.k := ⟨L.ground,L.game,L.arena,L.score,H⟩

theorem kit_valid [L.CoreScores] [L.Table] : (L.kit H).Valid :=
  ⟨L.operators,CoreScores.play⟩

example [L.CompactLaws] : ContinuousConstSMul (L.kit H).G.Z (L.kit H).G.Pt := by infer_instance

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
