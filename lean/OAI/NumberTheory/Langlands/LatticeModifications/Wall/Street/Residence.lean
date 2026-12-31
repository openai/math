module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Theatre
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Shingle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Mirror
public import OAI.NumberTheory.Langlands.AG.QIdeal.Basic

/-!
# Physical marker criterion
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}
variable {c : S.Center} {F : FieldOver R.toGround} {C : Scene S F}
    {t : Tag R.p F.K} {h : ∀ j, C.tag j = t}

/-- Interpretation of a marker ideal, on one classical Scene. -/
structure Residence (c : S.Center) (C : Scene S F) (t : Tag R.p F.K)
    (h : ∀ j, C.tag j = t) (I : QIdeal (theatre c))
    (W : ℝ → Set C.Strings) : Prop where
  sub (D) : 0 < D → W D ⊆ c.tube C t h D
  anti : AntitoneOn W (Set.Ioi 0)
  hit {D} (pos : 0 < D) {x : C.Strings} {v : theatre c (shingle F t D)} :
    c.Mirrors t D x v → (I.val v = ⊥ ↔ x ∈ W D)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
