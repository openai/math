module

public import OAI.NumberTheory.Langlands.LatticeModifications.Author.ClerkLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Author.ClerkProof
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.WageClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Close.AngleClose
import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw.CloseDay
import OAI.NumberTheory.Langlands.BookClose
import OAI.NumberTheory.Langlands.LatticeModifications.SealClose
import OAI.NumberTheory.Langlands.LatticeModifications.Author.ClosePrint

/-!
# Clerk closure

Closure wiring; results subject to upstream proofs and CI.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Author

attribute [local instance]
  Emission.resizeWageOk
  Teller.Close.angle
  DayLaw.proved
  Lab.BookLaw.proved
  sealLaw
  printLaw

public theorem clerkLaw : ClerkLaw := by
  exact ClerkLaw.build

end OAI.NumberTheory.Langlands.LatticeModifications.Author
