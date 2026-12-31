module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Active
import OAI.NumberTheory.Langlands.LatticeModifications.Single.NarrowProof
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.BonanzaClosure

/-!
# Activation via Bonanza
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

public theorem narrowAPI [Serre.Available.{0}] : NarrowAPI := by
  let : Cuisine.Bonanza := Cuisine.bonanza
  exact of_bonanza

end OAI.NumberTheory.Langlands.LatticeModifications.Single
