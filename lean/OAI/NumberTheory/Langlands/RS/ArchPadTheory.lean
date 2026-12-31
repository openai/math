module

public import OAI.NumberTheory.Langlands.RS.ArchPadTheory.ArchPadAPI
import OAI.NumberTheory.Langlands.ArchPadProof
import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.LocalTateClosure
import OAI.RepresentationTheory.Langlands.DenseClosure
import OAI.RepresentationTheory.Langlands.TowerClosure
import OAI.RepresentationTheory.Langlands.MapClosure

/-! Closure: ArchPadTheory. -/

public section

namespace OAI.NumberTheory.Langlands.RS

open RepresentationTheory.Langlands

theorem haveArchPadTheory (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] :
    ArchPadTheory K := by
  have : LocalTate := localTate
  have : PrincipalDense := principalDense
  have : HasArchTower := hasArchTower
  have : HasArchMap := hasArchMap
  exact archPadTheory (stdCharacter_ne_one K)

end OAI.NumberTheory.Langlands.RS
