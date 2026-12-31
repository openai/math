module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Finale
public import OAI.NumberTheory.Langlands.FundamentalCurve.Level
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCylRules.CylAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.WeighProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.HelmProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.PortProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.ProveVisible
import OAI.NumberTheory.Langlands.FundamentalCurve.ProveRules
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.UnaryStage
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Chime

/-!
# The full curve curtain call
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open HeckeLFunctions Align ED Pairing Forms
open scoped BenchKit

variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
  [SecondCountableTopology T.K]

variable [Division] [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
variable [HaveHeightSpectrum]
variable [HaveCurve] [HaveUnaryGates] [HaveCylRules]

local notation "F" => (full : T.Level)

public theorem curtain [(F).BenchKit] [(F).Running] [(F).Gala]
    [B.R.Spot] [(F).WindowDepth] [(F).arena.Rich] [(F).wires.Compactifies] [(F).ground.DivPull]
    {m : Metering ((F).groundKit (F).harmonic)} (v : m.Valid)
    (fa : Factory m) (g : Encores m) :
    m.Refs (F).divDeg := by
  refine encores_refs g ?_
  let c := @curveRules B inferInstance T inferInstance F inferInstance inferInstance
  let j := @operators B inferInstance T inferInstance F inferInstance
  let l := j.single_localizes
  intro s
  exact weigh (helm (c.seesCurve j l) (Game.chime l c.single)
    (Game.port c c.orderRules j l) v fa)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
