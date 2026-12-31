module

public import OAI.NumberTheory.Langlands.Recur
import OAI.NumberTheory.Langlands.RecurProof
import OAI.RepresentationTheory.Langlands.CanInductClosure
import OAI.RepresentationTheory.Langlands.RegularClosure

namespace OAI.RepresentationTheory.Langlands

open NumberTheory.Langlands

public theorem hasArchRecur : HasArchRecur := by
  let := canInduct
  let := hasLowerRegular
  exact HasArchRecur.of_regular

end OAI.RepresentationTheory.Langlands
