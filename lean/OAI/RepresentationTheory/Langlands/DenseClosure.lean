module

public import OAI.RepresentationTheory.Langlands.PrincipalDense.Dense
import OAI.NumberTheory.Langlands.Arch.Subrep.Finish
import OAI.RepresentationTheory.Langlands.AdjunctionClosure
import OAI.RepresentationTheory.Langlands.ArchAdmissibilityClosure

namespace OAI.RepresentationTheory.Langlands

open NumberTheory.Langlands

public theorem principalDense : PrincipalDense :=
  @Arch.Subrep.main hasArchAdjunction hasArchAdmissibility

end OAI.RepresentationTheory.Langlands
