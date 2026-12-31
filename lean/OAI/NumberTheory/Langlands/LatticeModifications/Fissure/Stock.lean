module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Bounty
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind

/-! # Stock premise for sale -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

/-- Kit vacancy and slot factorization at this assignment. -/
structure Stock (s : PIT.Station I) (p : Lamps M) (slots : Finset ℕ) : Prop where
  aboard : Aboard s p
  split : ∀ᶠ i in s.U.f, ∀ A B, Allocated slots A B →
    A ∪ B ⊆ (s.K i).tokens →
      ((M.book i).mul A B (A ∪ B)).IsIso

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
