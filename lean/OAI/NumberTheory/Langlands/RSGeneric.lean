module

public import OAI.NumberTheory.Langlands.Arch.ArchWhittakerBasic
public import OAI.NumberTheory.Langlands.BZ.Whittaker
public import OAI.NumberTheory.Langlands.HilbRep.Sm
public import OAI.NumberTheory.Langlands.AutoFamily
public import OAI.NumberTheory.Langlands.PlacesBasic

/-!
# Genericity uniformly in the place
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {n : ℕ}

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]

open Classical in
/-- Existence of a nonzero Whittaker functional for some nontrivial additive
character, on the smooth vectors (and continuous in the archimedean case).
Uses the definitions in Arch and BZ. -/
def HilbRep.Generic (π : HilbRep (MGL n K)) : Prop :=
  if _ : IsArch K then Arch.Generic π
  else ∃ ψ : AddCharacter K, ψ ≠ 1 ∧ BZ.wh ψ π.sm ≠ ⊥

theorem HilbRep.generic_arch [IsArch K] (π : HilbRep (MGL n K)) :
    π.Generic ↔ Arch.Generic π :=
  iff_of_eq (dite_eq_left (inferInstance : IsArch K))

theorem HilbRep.generic_nonarch [IsUltrametricDist K] (π : HilbRep (MGL n K)) :
    π.Generic ↔ ∃ ψ : AddCharacter K, ψ ≠ 1 ∧ BZ.wh ψ π.sm ≠ ⊥ :=
  iff_of_eq (dite_eq_right (not_isArch K))

/-- Genericity of a class. -/
def HilbDual.Generic (π : HilbDual (MGL n K)) : Prop :=
  π.rep.Generic

end

/-- Genericity at every place. -/
def AutoFamily.Generic {F : Type} [Field F] [NumberField F] (π : AutoFamily F n) : Prop :=
  ∀ v, (π v).Generic

end OAI.NumberTheory.Langlands
