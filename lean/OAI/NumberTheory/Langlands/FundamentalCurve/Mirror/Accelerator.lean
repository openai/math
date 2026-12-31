module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Origin
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Boosts
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.LeaseTile

/-! Booster with canonical provenance. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion
open Code
open scoped Ac Space

set_option autoImplicit false

open AlignCal Entangle Var
open scoped Matrix.Norms.Elementwise
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C}

variable [Measured C] [TensorMeasured C]
variable [LengthComplete C]
variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]

open Filter
open _root_.Topology
variable {W : Bank N}


open Press

class Accelerator : Prop where
  boosts {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel N] [Tensor C] [Abel C]
    [Measured N] [Measured C] [TensorMeasured C] [LengthComplete C]
    [Space N] [Space C] [SpaceTensor N] [SpaceTensor C]
    {S : Stage M N C} [Wired S] {W : Bank N} :
      W.Deep → S.Laws → Glues S → Boosts S (index M) (Origin S W) W.signs

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
