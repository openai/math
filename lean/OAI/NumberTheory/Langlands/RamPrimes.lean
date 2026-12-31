module

public import OAI.NumberTheory.Langlands.FrobLaw
import OAI.NumberTheory.Langlands.FinPlace.EventuallyRam

public section

open Filter

namespace OAI.NumberTheory.Langlands

lemma finite_ramPrimes (K : Type) [Field K] [NumberField K] : (ramPrimes K).Finite := by
  have h := eventually_cofinite.mp (FinPlace.eventually_ramIdx ℚ K)
  apply (h.image FinPlace.p).subset
  rintro p ⟨w, rfl, hw⟩
  exact ⟨w, hw, rfl⟩

end OAI.NumberTheory.Langlands
