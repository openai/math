module

public import OAI.NumberTheory.Langlands.ArchGLDefs
public import OAI.NumberTheory.Langlands.BZ.Blocks
public import OAI.NumberTheory.Langlands.HilbDual.BZIrr
public import OAI.NumberTheory.Langlands.AutoFamily
public import OAI.NumberTheory.Langlands.PlacesBasic

/-! Temperedness at any place via archimedean blocks or segments. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {n : ℕ}

namespace HilbDual

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] (π : HilbDual (MGL n K))

open Classical in
def Tempered : Prop :=
  if h : IsArch K then π.ArchTempered
  else
    have := (LocalFld.dichotomy K).resolve_left h
    π.toIrr.Tempered

theorem tempered_arch [IsArch K] : π.Tempered ↔ π.ArchTempered :=
  iff_of_eq (dite_eq_left (inferInstance : IsArch K))

theorem tempered_nonarch [IsUltrametricDist K] : π.Tempered ↔ π.toIrr.Tempered :=
  iff_of_eq (dite_eq_right (not_isArch K))

end HilbDual

def AutoFamily.Tempered {F : Type} [Field F] [NumberField F] (π : AutoFamily F n) : Prop :=
  ∀ v, (π v).Tempered

end OAI.NumberTheory.Langlands
