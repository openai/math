module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Wave
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.JumpProof
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.WindProof
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.SmolderProof
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Flame
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Fold
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.FoldTurn
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Real

/-!
# Rigidity
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

public theorem rigidity : Rigidity :=
  fold_turn (flame wind smolder jumps) fold angularReal

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
