module

public import OAI.NumberTheory.Langlands.AutDefs
public import OAI.NumberTheory.Langlands.SatakeDefs
public import OAI.NumberTheory.Langlands.PlacesLocal

/-! Satake multiset at a finite place (for use at spherical places). -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

abbrev UCusp.satake (π : UCusp F n) (v : FinPlace F) : Multiset ℂ :=
  HilbDual.satake (π.loc v)

end OAI.NumberTheory.Langlands
