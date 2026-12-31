module

public import OAI.NumberTheory.Langlands.CouplingAttainment
public import OAI.NumberTheory.Langlands.FlagSeparation
public import OAI.NumberTheory.Langlands.TFun.Coeff
public import OAI.Probability.Langlands.Amal.Sections
public import OAI.Probability.Langlands.Amal.Pins

/-!
# Amalgamation: pins supply

Interface for use instead of P4 neutral:amalgamate.
-/

public section
namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

class AmalgamationAPI : Prop where
  amalgamate {A B : Ac.{0}}
    [Tensor A] [Abel A] [Measured A] [TensorMeasured A] [LengthComplete A]
    [Tensor B] [Abel B] [Measured B] [TensorMeasured B] [LengthComplete B]
    [QLinear A] [AllLengths A]
    (ha : BatteryRich A) (hb : BatterySequences B) (hs : HasSeed A)
    (j : TFun A B) (hj : j.toAF.Scales 1)
    (he : j.External) (hd : SectionDescent j)
    {Λ : Type} [Countable Λ] (x : Tuple Λ B) (hx : len B x.obj = 1) :
    Supply j x

end OAI.Probability.Langlands.Amal

