module

public import OAI.NumberTheory.Langlands.TFun.Coeff
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.Law.Closed

/-!
Representability of realizable laws by functors into external models.
More precisely one can realize into a step, but here we retain only basic
consequences.
-/

public section

namespace OAI.NumberTheory.Langlands

open Law

variable {C A E : Ac.{0}}
    [Tensor A] [Abel A] [Measured A]
    [Tensor E] [Abel E] [Measured E]

theorem TFun.External.realizable {j : TFun A E} (h : j.External) (F : AF C E) :
    Realizable (observe F j.toAF) :=
  Realizable.pull h F

namespace Law

class ModelAPI : Prop where
  model {C A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
    {L : TLaw C A} (h : Realizable L) :
    ∃ (E : Ac.{0}) (_ : Tensor E) (_ : Abel E) (_ : Measured E) (_ : TensorMeasured E)
      (_ : LengthComplete E) (j : TFun A E) (F : AF C E),
      j.External ∧ j.toAF.Scales 1 ∧ L = observe F j.toAF

theorem Realizable.model [TensorMeasured A] [ModelAPI]
    {L : TLaw C A} (h : Realizable L) :
    ∃ (E : Ac.{0}) (_ : Tensor E) (_ : Abel E) (_ : Measured E) (_ : TensorMeasured E)
      (_ : LengthComplete E) (j : TFun A E) (F : AF C E),
      j.External ∧ j.toAF.Scales 1 ∧ L = observe F j.toAF :=
  ModelAPI.model h

end Law
end OAI.NumberTheory.Langlands
