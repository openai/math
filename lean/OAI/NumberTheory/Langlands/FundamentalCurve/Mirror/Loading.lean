module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Plate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Origin
public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Coupon

/-! Loading from joint chart seeds. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
open Var Spindle ED Code Torsion AlignCal
set_option autoImplicit false

class Loading [Phases] [Division] [TorsionData] [UnaryLaws] : Prop where
  load {M : ModeAlg} {N C : Ac.{0}}
    [Tensor N] [Abel N] [Tensor C] [Abel C]
    [Measured N] [Measured C] [TensorMeasured N] [TensorMeasured C]
    [LengthComplete N] [LengthComplete C]
    [Space N] [SpaceTensor N] [Space C] [SpaceTensor C]
    [QLinear N] [QLinear C]
    {S : Stage M N C} [Wired S] {W : Bank N} :
    W.Deep → S.Laws → Seeds (index M) (Origin S W) → (catalog S W).Loaded

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
