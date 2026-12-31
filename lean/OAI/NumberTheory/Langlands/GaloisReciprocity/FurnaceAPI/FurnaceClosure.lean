module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.FurnaceAPI.FurnaceAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.MechanicsProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace.Combustion
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.SlopeAPI.SlopeFinal

/-!
# Furnace theorem

Pressure argument on envelopes.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

theorem FurnaceAPI.proved : FurnaceAPI := by
  have := Seat.SlopeAPI.proved
  exact Furnace.laws fun h u => Furnace.mechanics h u

end OAI.NumberTheory.Langlands.GaloisReciprocity
