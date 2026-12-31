module

public import OAI.NumberTheory.Langlands.ArchGLDefs
public import OAI.NumberTheory.Langlands.ParamArchDefs

/-!
# Parameter of an archimedean tempered representation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {n : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

/-- Parameter of a tempered representation. -/
def HilbDual.archParam (π : HilbDual (MGL n K)) : Param (LocalWeil K) :=
  (π.archBlocks.map (ArchBlock.param K)).sum

/-- Correspondence (tempered case) for Hilbert representations. -/
abbrev HilbRep.ArchRec (π : HilbRep (MGL n K)) (P : Param (LocalWeil K)) : Prop :=
  ArchGL.Of π P.archBlocks

/-- Correspondence (tempered case). -/
abbrev HilbDual.ArchRec (π : HilbDual (MGL n K)) (P : Param (LocalWeil K)) : Prop :=
  π.rep.ArchRec P

end OAI.NumberTheory.Langlands
