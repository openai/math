module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import OAI.NumberTheory.Langlands.GaloisBasic

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable (p : ℕ) [Fact p.Prime]

/-- Chosen algebraic closure of `ℚ_[p]`. -/
abbrev QpBar := AlgClosure ℚ_[p]

/-- The absolute Galois group at `p`. -/
abbrev Gp := AbsGal ℚ_[p]

end OAI.NumberTheory.Langlands
