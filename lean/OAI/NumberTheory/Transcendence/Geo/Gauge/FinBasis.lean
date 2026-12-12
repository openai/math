module

public import OAI.NumberTheory.Transcendence.Geo.Gauge.Sys
public import OAI.NumberTheory.Transcendence.Lefschetz.HBFinite

/-! # Standard Betti basis
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell
variable {K : Type} [Field K]

/-- Canonically chosen Betti basis. -/
abbrev finBBasis [HBFinite] (X : Cell (SchFT K)) (s : K →+* ℂ) (i : ℤ) :
    X.BBasis s i (Fin (Module.finrank ℚ (X.HB (Sp.pt s) ℚ i))) :=
  Module.finBasis ..

end OAI.NumberTheory.Transcendence.Cell
