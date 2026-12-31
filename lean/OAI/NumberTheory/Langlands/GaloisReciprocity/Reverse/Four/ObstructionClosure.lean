module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Four.Obstruction
import OAI.NumberTheory.Langlands.PNT.ClosureDensity

/-! Interpolation obstruction in n = 2. -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Four

public theorem obstruction (F : Type) [Field F] [NumberField F] (ℓ : ℕ) [Fact ℓ.Prime] :
    Obstruction F ℓ := by
  have := PNT.frobeniusDensity
  exact of_density F ℓ

public theorem obstruction_two : Obstruction ℚ 2 :=
  obstruction ℚ 2

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Four
