module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.HavePricing
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI

/-!
# Total pricing on Level pool
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Shadow

variable [HavePricing] {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] (L : T.Level) [L.CoreScores]

local instance play' : Scores.Play (W := L.wires.Live) B.model L.score :=
  CoreScores.play (L := L)

local instance pencils' [B.model.Pencils] : Model.Pencils (W := L.wires.Live) B.model :=
  (inferInstance : B.model.Pencils)

public theorem priced [Uncountable B.k] [B.model.Pencils] [L.Running] :
    (L.score.meter B.k).Priced :=
  L.frame_good.pricedEngine L.engine_valid

public theorem pricedWire (hp : (L.score.meter B.k).Priced)
    {X : B.R.NG} (hx : 0 < L.wires.size X) : (L.wires.meter X).Priced :=
  L.frame_good.pricedWire hp hx

public theorem carries_agrees [L.Running] [(L.score.meter B.k).Regular]
    (ℓ : L.H.TorsionLength) (h : ℓ.Tariff) :
    (L.score.meter B.k).Carries (L.frame.fee L.boiler ℓ) ∧
    L.frame.Agrees L.boiler ℓ (L.frame.fee L.boiler ℓ) :=
  (HavePricing.pool L.frame_good).fee L.boiler_valid L.boiler_tensorial ℓ h

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
