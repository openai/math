module

public import OAI.NumberTheory.Langlands.Law.Calc
public import OAI.NumberTheory.Langlands.LawModel
public import OAI.NumberTheory.Langlands.Law.PortExtension

import OAI.NumberTheory.Langlands.ModelProof
import OAI.NumberTheory.Langlands.Law.PortProof
import OAI.NumberTheory.Langlands.Serre.AbelClosure

/-! Closure of basic law theory. -/

namespace OAI.NumberTheory.Langlands.Law

public instance calcAPI : Calc := by
  exact proveCalc

public instance modelAPI : ModelAPI := by
  exact proveModel

public instance portExtension : PortExtension := by
  exact provePortExtension

public instance portCriterion : PortCriterion := by
  exact provePortCriterion

end OAI.NumberTheory.Langlands.Law
