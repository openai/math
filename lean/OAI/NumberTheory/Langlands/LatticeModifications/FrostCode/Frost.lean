module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Rental
public import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Manometer

/-!
# Uniform temperatures for winter
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

structure FrostCode (d : ℕ) where
  temp : ℕ → ℝ → ℝ
  pos : ∀ n x, 0 < x → 0 < temp n x
  dial : Boiler.Manometer → Kiln.Dial
  size : ∀ M, (dial M).size = d+1

abbrev FrostCode.suit {d} (ω : FrostCode d) (Z : Finset ℕ) :=
  ω.temp (d * Z.card)

end OAI.NumberTheory.Langlands.LatticeModifications
