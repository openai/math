module

public import OAI.NumberTheory.Langlands.ArchBlock.ArchBlockLines
public import OAI.NumberTheory.Langlands.ParamArchDefs

/-!
# Line expansion for archimedean parameters
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  (P : Param (LocalWeil K))

/-- Multiset of characters for expanding the gamma factor / forming principal series. -/
def archLines : Multiset (LocalChar K) :=
  P.archBlocks.bind (fun b => ↑(b.lines K))

end OAI.NumberTheory.Langlands.Param
