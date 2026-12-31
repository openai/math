module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCDefs
import OAI.NumberTheory.Langlands.LocalWeil.Topology
import OAI.NumberTheory.Langlands.FRep.NoSmall

/-!
# Auxiliary facts for finite LLC statement
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

open WeilDegree

theorem finite_inertia (P : Param (LocalWeil K × SU2)) :
    ((fun x => P.rep.ρ (x, 1)) '' inertia (LocalWeil K)).Finite := by
  let f := ContinuousMonoidHom.inl (LocalWeil K) SU2
  have h := P.isContinuous_rep.comp f.toMonoidHom f.continuous
  exact h.openKer.finite_image compact_ker

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
