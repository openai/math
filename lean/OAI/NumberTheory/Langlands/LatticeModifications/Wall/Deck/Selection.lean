module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot
public import OAI.NumberTheory.Langlands.AG.GD.Pixel

/-! # Selections and uniform localization -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
open AG Space GD _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
variable (Y : Deck O σ)

/-- We select a union of components. Require properness over `O.sp`
(the ordinary case is automatic since there are no vector coordinates). -/
structure Selects (s : Y.special.gd.Pixel) : Prop where
  whole (x) : x ∈ s.set → ∃ T ∈ irreducibleComponents _, x ∈ T ∧ T ⊆ s.set
  proper : PQPProper (s.inc ≫ Y.special.map)

/-- A locus that keeps clear of unselected geometry to uniform positive
precision: tested by depth of each equation cutting out the selection
on each affine chart (arbitrary maps even). -/
def Clings {F : FieldOver R.toGround} (Z : Set (Y.space F.ring))
    (s : Y.special.gd.Pixel) : Prop :=
  ∀ {A} (y : Y.space A) (f : A),
  (∀ P, point y P ∈ ptMap Y.spIncl '' s.set → f ∈ P.asIdeal) →
  ∃ c < 1, ∀ g : A ⟶ F.ring, Y.space.map g y ∈ Z →
    ‖(g f : unitBall F.K)‖ ≤ c

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
