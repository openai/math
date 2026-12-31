module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Illustrated
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tile
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Bloom
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Valid
public import OAI.NumberTheory.Langlands.SeparatingFlags

/-!
# Mirror Factory

The B-marker construction from a rigged A-side stage.
Closure specializes to compatible ED structures with laws.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion Spindle Var
open scoped Ac Space
set_option autoImplicit false

class Factory [Division] [TorsionData] [Phases] : Prop where
  illustrate
    {M : ModeAlg} {N C : Ac.{0}}
    [Tensor N] [Abel N] [Tensor C] [Abel C]
    [Measured N] [Measured C] [TensorMeasured N] [TensorMeasured C]
    [LengthComplete N] [LengthComplete C]
    [Space N] [SpaceTensor N] [Space C] [SpaceTensor C]
    [QLinear N] [QLinear C]
    {S : Stage M N C} {H : S.Horizons} {W : Bank N} :
      Separating N → Linear S.amp.toAF → W.Deep →
      S.Valid H → Bloom S → Illustrated S

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
