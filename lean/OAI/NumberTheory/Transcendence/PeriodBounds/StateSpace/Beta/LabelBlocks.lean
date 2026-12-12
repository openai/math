module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RegionOp
import Mathlib.Data.Matrix.Block

/-!
# Triangularity on band labels

Integral matrices act naturally on groups of digit labels.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

variable [Digit] {ι κ : Type} [Fintype ι]

namespace Region

lemma op_apply (J : Region) (g : Matrix κ ι ℤ) (x : Labels (J.all ι)) (i) :
    J.op g x i = ∑ j, g i j • x j := by
  exact Finset.sum_congr rfl (fun _ _ => (zsmul_eq_mul ..).symm)

/-- Integral matrices commute with the same group homomorphism on each wire. -/
lemma op_natural (J K : Region) (d : Word J →+ Word K) (g : Matrix κ ι ℤ)
    (x : Labels (J.all ι)) (i) :
    d (J.op g x i) = K.op g (fun j => d (x j)) i := by
  erw [op_apply, op_apply]
  exact (map_sum d _ _).trans (Finset.sum_congr rfl fun _ _ => map_zsmul ..)

end Region

/-- Integral matrices are triangular on labels in the band-partition chart. -/
lemma DigitBand.Parts.triangular_op {J K L : Region}
    (p : (J.all ι).Parts (K.all ι) (L.all ι)) (g : Matrix ι ι ℤ) :
    Triangular p.split p.split (J.op g) (K.op g) (L.op g) := by
  refine p.good.triangular p.good _ _ _ ?_ ?_
  · intro x
    funext i
    exact J.op_natural K (Word.good_split (p i)).proj g x i
  · intro x
    funext i
    exact (L.op_natural J (Word.good_split (p i)).incl g x i).symm

namespace Region

lemma op_zero_matrix (J : Region) (x : Labels (J.all ι)) :
    J.op (0 : Matrix κ ι ℤ) x = 0 := by
  funext i
  rw [op_apply]
  exact Finset.sum_eq_zero fun _ _ => zero_zsmul _

variable [Fintype κ]
variable (J : Region) (g : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ)

lemma divide_op (x : Labels (J.all ι)) (y : Labels (J.all κ)) :
    (J.all (ι ⊕ κ)).divide (J.op g ((J.all (ι ⊕ κ)).divide.symm (x,y))) =
      (J.op g.toBlocks₁₁ x + J.op g.toBlocks₁₂ y,
        J.op g.toBlocks₂₁ x + J.op g.toBlocks₂₂ y) := by
  erw [op_eq, ← Matrix.fromBlocks_toBlocks (g.map _), Matrix.fromBlocks_mulVec]
  rfl

/-- Triangular action on wires, hence on band labels. -/
lemma triangular_divide (h : g.toBlocks₁₂ = 0) :
    Triangular (J.all (ι ⊕ κ)).divide.toEquiv (J.all (ι ⊕ κ)).divide.toEquiv (J.op g)
      (J.op g.toBlocks₁₁) (J.op g.toBlocks₂₂) := by
  refine ⟨J.op g.toBlocks₂₁, fun q k => (J.divide_op g q k).trans ?_⟩
  erw [h, op_zero_matrix, add_zero]
  exact Prod.ext rfl (add_comm ..)

end Region

end OAI.NumberTheory.Transcendence.PeriodBounds
