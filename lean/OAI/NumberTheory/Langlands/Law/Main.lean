module

public import OAI.NumberTheory.Langlands.Law.Join
public import OAI.NumberTheory.Langlands.CouplingAttainment
public import OAI.NumberTheory.Langlands.FlagSeparation

/-! Central law APIs: obtaining attainment, joining, coupling from seed. -/

public section
namespace OAI.NumberTheory.Langlands.Law

class AttainAPI : Prop where
  attains {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [LengthComplete A] [QLinear A] [AllLengths A]
    (hs : HasSeed A) (ha : BatteryRich A) : Attains A

class JoinAPI : Prop where
  join {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    [QLinear A] [AllLengths A]
    (hs : HasSeed A) : JoinPrinciple A

class CoupleAPI : Prop where
  couples {A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    (join : JoinPrinciple A) : Couples A

end OAI.NumberTheory.Langlands.Law

