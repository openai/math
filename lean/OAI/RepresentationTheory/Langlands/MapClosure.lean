module

public import OAI.NumberTheory.Langlands.ArchIndMap
import OAI.NumberTheory.Langlands.MapProof
import OAI.RepresentationTheory.Langlands.CoreClosure
import OAI.RepresentationTheory.Langlands.RegularClosure

namespace OAI.RepresentationTheory.Langlands

open NumberTheory.Langlands

public theorem hasArchMap : HasArchMap :=
  @proveMap hasArchInd hasLowerRegular

end OAI.RepresentationTheory.Langlands
