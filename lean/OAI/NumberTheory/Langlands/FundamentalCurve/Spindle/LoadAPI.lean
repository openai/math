module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Album.Performance
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Coupon

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open Var

/-- Calibration seeds that admit joint performances load the album. -/
class LoadAPI : Prop where
  loaded
    {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
    {S : Stage M N C} [Measured C] [LengthComplete C]
    (b : Album S) :
    AlignCal.Seeds ![M.a⁻¹,1] b.PlaysFor → b.Loaded

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
