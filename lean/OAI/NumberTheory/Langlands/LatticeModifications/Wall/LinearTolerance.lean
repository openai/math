module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance

/-!
# Looseness of any fixed model with sufficiently small perturbations
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S} {N : Precision S}

namespace Crewed

def Deep (N : Precision S) (d : ℕ) : Prop :=
  ∀ (j : S.Panel) (n : ℕ+), N j = some n → d ≤ n

class LinearToleranceLaw (S : Shape R) : Prop where
  tolerance {O : Layer S} {T} {M : Model O T} (x : M.Valid) :
    ∃ d : ℕ, ∀ ⦃N : Precision S⦄, Deep N d → M.Loose N

end Crewed

alias Model.Valid.tolerance := Crewed.LinearToleranceLaw.tolerance

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
