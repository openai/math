module

public import OAI.NumberTheory.Langlands.ArchIndCore
import OAI.RepresentationTheory.Langlands.CanInductClosure
import OAI.RepresentationTheory.Langlands.RegularClosure

namespace OAI.RepresentationTheory.Langlands

open NumberTheory.Langlands

public theorem hasArchInd : HasArchInd := by
  let := canInduct
  let := hasLowerRegular
  exact HasArchInd.of_regular

end OAI.RepresentationTheory.Langlands
