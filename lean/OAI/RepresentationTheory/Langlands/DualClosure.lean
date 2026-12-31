module

public import OAI.NumberTheory.Langlands.ArchIndDual
import OAI.NumberTheory.Langlands.DualProof
import OAI.RepresentationTheory.Langlands.CoreClosure
import OAI.RepresentationTheory.Langlands.RegularClosure

namespace OAI.RepresentationTheory.Langlands

open NumberTheory.Langlands

public theorem hasArchDual : HasArchDual :=
  @proveDual hasArchInd hasLowerRegular

end OAI.RepresentationTheory.Langlands
