module

public import OAI.NumberTheory.Langlands.ArchIndTower
import OAI.NumberTheory.Langlands.TowerProof
import OAI.RepresentationTheory.Langlands.CanInductClosure
import OAI.RepresentationTheory.Langlands.RegularClosure

namespace OAI.RepresentationTheory.Langlands

open NumberTheory.Langlands

public theorem hasArchTower : HasArchTower := by
  let := canInduct
  let := hasLowerRegular
  exact HasArchTower.of_regular

end OAI.RepresentationTheory.Langlands
