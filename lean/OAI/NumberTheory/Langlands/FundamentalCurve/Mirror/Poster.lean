module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Illustrated
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Plate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Laws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Bloom

/-! Everything after supplying coins and loading the stop policy. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
open Var Spindle ED Torsion Code
set_option autoImplicit false

class Poster [Division] [TorsionData] [Phases] [UnaryLaws] : Prop where
  finish {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel N] [Tensor C] [Abel C]
    [Measured N] [Measured C] [TensorMeasured C] [LengthComplete N] [LengthComplete C]
    [Space N] [SpaceTensor N] [Space C] [SpaceTensor C]
    {S : Stage M N C} [Wired S] {W : Bank N} :
    W.Deep → S.Laws → Bloom S → Change S W → (catalog S W).Loaded → Illustrated S


end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
