module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.TenancyLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Persona.TenancyProof
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.Author.ClerkClosure

/-! Tenancy closure. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Persona

public theorem leaseLaw : LeaseLaw := by
  exact @letsUponClerk DayLaw.proved Lab.BookLaw.proved sealLaw Author.clerkLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Persona
