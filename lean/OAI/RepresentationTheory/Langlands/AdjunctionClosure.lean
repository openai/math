module

public import OAI.NumberTheory.Langlands.Adjunction
import OAI.NumberTheory.Langlands.AdjunctionProof
import OAI.RepresentationTheory.Langlands.CoreClosure
import OAI.RepresentationTheory.Langlands.RegularClosure

namespace OAI.RepresentationTheory.Langlands

open NumberTheory.Langlands

public theorem hasArchAdjunction : HasArchAdjunction :=
  @proveAdjunction hasArchInd hasLowerRegular

end OAI.RepresentationTheory.Langlands
