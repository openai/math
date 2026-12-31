module

public import OAI.NumberTheory.Langlands.Defect
public import Mathlib.Data.Fintype.Defs

/-!
# A common refinement witnessing a relation
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Layout

variable {C : Ac} [Abel C] (ℓ : Length C ℝ) {X : C} {ι κ : Type*}

/-- Edge layout, with witnesses of R. Here we keep a small finite index. -/
def Stitch (L : Layout X ι) (M : Layout X κ) (R : ι → κ → Prop) (ε : ℝ) : Prop :=
  ∃ (E : Type) (_ : Fintype E) (a : E → ι) (b : E → κ) (N : Layout X E),
    (∀ i, R (a i) (b i)) ∧
    N.defect ℓ ≤ ε ∧ N.Refines ℓ L a ε ∧ N.Refines ℓ M b ε

end OAI.NumberTheory.Langlands.Layout
