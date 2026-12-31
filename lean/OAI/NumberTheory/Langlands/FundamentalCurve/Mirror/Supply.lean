module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.LeaseTile
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.SeparatingFlags

/-! Passive capsule production. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
open ED Code Torsion
set_option autoImplicit false

class Supply [Phases] [Division] [TorsionData] [UnaryLaws] : Prop where
  capsules {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
    [LengthComplete N] [Space N] [SpaceTensor N] [QLinear N] {W : Bank N} :
    Separating N → W.Deep → Press.HasCapsules W.signs

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
