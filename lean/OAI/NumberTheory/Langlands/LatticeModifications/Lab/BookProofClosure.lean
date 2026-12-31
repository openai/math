module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Book
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Catalog.BookProofMain

/-!
# Book closure

Conditional on Price and BUP theory.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab

theorem bookLaw [Price.InitialAPI] [BUP.Law] : BookLaw := by
  exact Catalog.bookLawProof

end OAI.NumberTheory.Langlands.LatticeModifications.Lab
