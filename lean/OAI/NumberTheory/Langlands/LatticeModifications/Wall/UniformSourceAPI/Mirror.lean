module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Source

/-!
Uniform aperture.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory Filter AG Space

variable {R : Roster} {S : Shape R}

open Ordnance

/-- One rate works across **all** coasts for the shallow well price construction. -/
class UniformSourceAPI (S : Shape R) : Prop where
  supply : (∃ A : Ordnance S, A.Tuned) →
    ∃ (a : Aperture S) (W : Founts S), (∀ x y, a.rate x = a.rate y) ∧ W.Valid ∧
      ∀ (A : Ordnance S), A.Tuned → A.Epoch → ∃ p : A.Birch, p.Source a W


end OAI.NumberTheory.Langlands.LatticeModifications.Wall
