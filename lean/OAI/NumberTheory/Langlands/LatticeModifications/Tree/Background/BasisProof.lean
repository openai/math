module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background.BasisTheorem.Basis
public import OAI.NumberTheory.Langlands.LatticeModifications.TicketLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background.Approximation
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background.Convergence

/-!
# Basis theorem (trees): proof
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background

open _root_.CategoryTheory Shuttle

theorem basisTheorem_aux [TicketLaw] : BasisTheorem := by
  intro _ I K _ T x U F m _ s _ age single i V g
    S w W _ _ Coef Q H Γ Seed X seeds boxes wire positive
  apply basis_of_rank boxes wire positive
  intro c r z E _ hc ha hE
  have cl : Closed (X.Raw Seed c) := ⟨.zero, .ext, .susp⟩
  have : Subsingleton (x.garden U F m).st.F := single
  apply approximation age.gift i hc ha hE cl
  intro a ha
  obtain ⟨_, ⟨e⟩, seed⟩ := seeds (a, 0)
  exact cl.iso e (.seed ha seed)

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background
