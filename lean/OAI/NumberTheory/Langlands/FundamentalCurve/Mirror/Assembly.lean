module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Factory
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Loading
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Poster
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Accelerator
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Currency
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Supply
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.PressAPI.API

/-! Factory assembly. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
open Var Spindle ED Code Torsion AlignCal
set_option autoImplicit false

theorem produce [Phases] [Division] [TorsionData] [UnaryLaws] [PhaseLaws]
    [CalibrationTheory] [Press.PressAPI]
    [Loading] [Supply] [Currency] [Accelerator] [Poster]
    {M : ModeAlg} {N C : Ac.{0}}
    [Tensor N] [Abel N] [Tensor C] [Abel C]
    [Measured N] [Measured C] [TensorMeasured N] [TensorMeasured C]
    [LengthComplete N] [LengthComplete C]
    [Space N] [SpaceTensor N] [Space C] [SpaceTensor C]
    [QLinear N] [QLinear C]
    {S : Stage M N C} {W : Bank N}
    {H : S.Horizons}
    (s : Separating N) (l : Linear S.amp.toAF) (h : W.Deep)
    (v : S.Valid H) (b : Bloom S) (g : Glues S) : Illustrated S := by
  let : Wired S := ⟨l⟩
  obtain ⟨O,o⟩ := v.oracle
  have coins := Currency.coin s h v.laws o
  have bp := Press.PressAPI.pencil v.laws.amp h.signs_closed
    (Supply.capsules s h) (Accelerator.boosts h v.laws g)
  have seeds := CalibrationTheory.seeds s v.laws o bp
  exact Poster.finish h v.laws b coins (Loading.load h v.laws seeds)

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
