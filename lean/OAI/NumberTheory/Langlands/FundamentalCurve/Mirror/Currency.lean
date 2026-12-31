module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Plate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.Oracle
public import OAI.NumberTheory.Langlands.SeparatingFlags

/-! Coins for the stop. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
open Var Spindle ED Code Torsion AlignCal
set_option autoImplicit false

class Currency [Phases] [Division] [TorsionData] [UnaryLaws] : Prop where
  coin {M : ModeAlg} {N C : Ac.{0}}
    [Tensor N] [Abel N] [Tensor C] [Abel C]
    [Measured N] [Measured C] [TensorMeasured N] [TensorMeasured C]
    [LengthComplete N] [LengthComplete C]
    [Space N] [SpaceTensor N] [Space C] [SpaceTensor C]
    [QLinear N] [QLinear C]
    {S : Stage M N C} [Wired S] {W : Bank N} {O : Oracle S} :
    Separating N → W.Deep → S.Laws → O.Valid → Change S W

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
