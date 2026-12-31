module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Play
public import OAI.NumberTheory.Langlands.AG.GD.Pixel

/-! # Localization and safety on sites -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
variable {Y : Deck O σ} {D : Setting R} {r : Reading D O}
variable {F : FieldOver R.toGround} {C : Scene S F}

namespace World
variable {X : Type} (W : World C σ X) (ct : Y.Activation r C)

/-- All sites in the ball realized reducing to a common selected root. -/
def Safe (s : Y.special.gd.Pixel) (d : D.Stone) (x : X) (c : ℝ) : Prop :=
  ∃ p : RootPt Y.special R.home, point p.pt ⊥ ∈ s.set ∧
  ∀ y ∈ W.ball x c, ∃ f v, W.has f v y ∧ ct.root d f v = p

/-- Real-valued bounded tape; whenever low, it is realized and localized. -/
structure Local (Z : Set (Y.space F.ring)) (d : D.Stone) (m : ℝ) (v : X → ℝ) : Prop where
  below : BddBelow (Set.range v)
  above x : v x ≤ m
  realized x : v x < m → ∃ f u, W.has f u x
  located {x f u} : W.has f u x → v x < m → ct.pt d f u ∈ Z

end World
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
