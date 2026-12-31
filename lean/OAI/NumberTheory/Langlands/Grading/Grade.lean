module

public import OAI.NumberTheory.Langlands.Defect
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Finite filtrations with specified graded object
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Abel C]

/-- Grading, from an object to a specified associated graded object.
The (partial functional) relations are the quotient maps to each summand
on their respective domains, which are the filtration terms. -/
structure Grading (X Y : C) (ι : Type*) [Fintype ι] [LinearOrder ι] where
  split : Split Y ι
  cut : ι → RelA X Y
  range (i) : (cut i).range = split.block i
  mulVal (i) : (cut i).mulVal = ⊥
  ker (i) : (cut i).ker =
    (Finset.univ.filter (· < i)).sup fun j => (cut j).dom
  total : Finset.univ.sup (fun i => (cut i).dom) = ⊤

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] {X Y Z W : C}

namespace Grading

/-- Associated graded of a subobject. -/
def grSub (G : Grading X Y ι) (A : Sb X) : Sb Y :=
  Finset.univ.sup fun i => (G.cut i).push A

/-- Associated graded of a relation. -/
def grRel (G : Grading X Y ι) (H : Grading Z W ι) (R : RelA X Z) : RelA Y W :=
  .ofSb <| Finset.univ.sup fun i => ((G.cut i).flip ≫ᵣ R ≫ᵣ H.cut i).sb

/-- The filtration splits over two block systems and the associated graded
of the first gives the second. -/
def Blockwise (G : Grading X Y ι) (S : Split X κ) (T : Split Y κ) : Prop :=
  ∀ i, (G.cut i).Blockwise S T

/-- Copy a layout through the filtration, allowing a change of presentations
on both sides. The copying itself is exact on the alternative presentations;
what can have small error is their transport to each of the endpoints. -/
def Copies (G : Grading X Y ι) (ℓ : Length C ℝ) (L : Layout X κ) (M : Layout Y κ)
    (ε : ℝ) : Prop :=
  ∃ (X' Y' : C) (S : Split X' κ) (T : Split Y' κ) (H : Grading X' Y' ι) (R : RelA X' X),
    H.Blockwise S T ∧ (H.grRel G R).defect ℓ ≤ ε ∧
    L.Aligns ℓ ⟨X', S, R⟩ ε ∧ M.Aligns ℓ ⟨Y', T, H.grRel G R⟩ ε

end Grading
end OAI.NumberTheory.Langlands
