module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio

/-! # Bare liner -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Liner

variable [Serre.Available.{0}]
variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {s : F.Setting} (l : F.Liner s)

structure Bare : Prop extends l.Tracks where
  iso (x p h) : (l.row x p h).IsIso

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Liner
