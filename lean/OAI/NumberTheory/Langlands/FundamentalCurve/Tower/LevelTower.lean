module

public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
public import OAI.NumberTheory.Langlands.Gal
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient

/-!
# A compact group of motions and its straight projections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

/-- Raw data of a tower over an arithmetic base. Laws in `Tower.Valid`.
The full group of motions is written as a product via a central time section. -/
structure Tower (B : Base) where
  K : Type
  [group : Group K]
  [topology : TopologicalSpace K]
  [galCompact : GalCompact K]
  motion (q : LieQuotient K) : PrimeMotion B.P q.G

namespace Tower

attribute [instance] group topology galCompact

variable {B : Base} (T : Tower B)

instance : MeasurableSpace T.K := borel _

instance : BorelSpace T.K := ⟨rfl⟩

/-- Group of motions. -/
abbrev Z := TimeGroup T.K

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
