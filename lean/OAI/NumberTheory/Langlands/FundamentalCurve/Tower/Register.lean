module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Registry
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Globe
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.PhaseConstruction
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Bar
import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.World.Thinning
import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Accounts
import OAI.NumberTheory.Langlands.FundamentalCurve.HavePrimeDistribution.Prime
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveComponent.Result

/-!
# The phase labels are universal and give the full classification
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open Standard

variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B)
  [SecondCountableTopology T.K] [T.Valid]

open Canvas
open scoped CanvasCast

variable [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
    [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]

theorem registers [HaveStabilizers] (b : T.canvas.Baton) :
    Registry b.phases.card := by
  have := HavePrimeDistribution.proved
  have := HaveComponent.proved
  exact { world := T.world
          tags := b.phases.tags
          simple := T.simple_plain
          universal := T.card_universal b
          thins := T.world.thins
          census := census T.world T.world.thins }

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
