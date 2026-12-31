module

public import OAI.NumberTheory.Langlands.TriCat

/-!
# Cuffs on triangles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TriCat

open CategoryTheory

variable {C : TriCat} {X Y : C}

/-- A pair of triangles `Y → X → Z`, `Z → X → Y` with specified composites.
We think of `q` as the cokernel of the period `p`, with companion `d` inducing
the identification of this cokernel to the kernel. -/
def CuffPair (p : X ⟶ X) (q : X ⟶ Y) (d : X ⟶ X) : Prop :=
  ∃ (r : Y ⟶ X) (Z : C) (a : X ⟶ Z) (b : Z ⟶ X),
    C.tri r a ∧ C.tri b q ∧ a ≫ b = p ∧ q ≫ r = d

def Cuff (p : X ⟶ X) (q : X ⟶ Y) : Prop := ∃ d, CuffPair p q d

def Cuffed (q : X ⟶ Y) : Prop := ∃ p, Cuff p q

/-- Closure under composition; isomorphisms included. -/
inductive CuffChain : {X Y : C} → (X ⟶ Y) → Prop
| single {X Y : C} {q : X ⟶ Y} (h : Cuffed q) : CuffChain q
| comp {X Y Z : C} {q : X ⟶ Y} {q' : Y ⟶ Z} (h : CuffChain q) (h' : CuffChain q') :
    CuffChain (q ≫ q')

end OAI.NumberTheory.Langlands.TriCat
