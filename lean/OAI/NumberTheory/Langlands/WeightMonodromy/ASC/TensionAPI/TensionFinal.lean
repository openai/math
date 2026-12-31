module

public import OAI.NumberTheory.Langlands.TensionAPI
import OAI.NumberTheory.Langlands.TensionProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.PureClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.RawAPI.RawFinal

/-!
# Final theorem for `TensionAPI`
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity

public theorem TensionAPI.proved : TensionAPI := by
  exact @tension_proof Seat.RawAPI.proved Seat.ResponseAPI.proved

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
