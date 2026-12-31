module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background.BasisTheorem.Basis
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background.BasisProof
import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.TicketClosure

/-!
# Basis theorem: closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background

theorem basisTheorem : BasisTheorem := by
  exact @basisTheorem_aux Shuttle.ticketLaw

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background
