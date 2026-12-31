module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Factory.PairingFactory
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.AccessAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.HeightAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.FactoryProof
import OAI.NumberTheory.Langlands.FundamentalCurve.PresCompat
import OAI.NumberTheory.Langlands.FundamentalCurve.Game
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLevelScores.ShadowClosureAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSupply.Pack
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveExtraScores.Extra
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveUnaryGates.Gates
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveColumnTest.Column
import OAI.NumberTheory.Langlands.FundamentalCurve.ShadeLoci

/-! Workshop factory closure, relative to elliptic-point inputs. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open Forms

public theorem Factory.spine {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    [Points B.k] [Points.HeightAPI B.k] [Points.AccessAPI B.k] :
    Factory T := by
  let : HasCompat B.k := ⟨Metering.ModelsStable.compat⟩
  let := HaveGame.proved
  let := HaveLevelScores.proved
  let := HaveSupply.proved
  let := HaveExtraScores.proved
  let := HaveUnaryGates.proved
  let := HaveColumnTest.proved
  exact factory

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
