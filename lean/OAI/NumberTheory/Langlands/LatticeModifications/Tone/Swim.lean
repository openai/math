module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet
public import OAI.NumberTheory.Langlands.TensorOp
public import OAI.NumberTheory.Langlands.ShapeBatch
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Carrying a pair through a contravariant tensor functor

Used to power matched splittings.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tone

open scoped Ac
open Palet

variable {C D : Ac} [Tensor C] [Tensor D]
variable {X Y Z : C} (f : Mor (X ⊗ₒ Y) Z) (A B : C)

theorem swim_eq :
    swim f A B = (tInterchange X A Y B).hom ≫ₐ f ▷ₐ _ := by
  unfold swim plug tInterchange
  simp

private theorem swim_op :
    (swim f A B).op =
      f.op ▷ₐ (A.op ⊗ₒ B.op) ≫ₐ (tInterchange X.op A.op Y.op B.op).inv := by
  rw [swim_eq]
  rfl

theorem swim_map (J : TFun C.op D) :
    J.map (swim f A B).op ≫ₐ (J.mul (X ⊗ₒ A).op (Y ⊗ₒ B).op).inv =
      (J.mul Z.op (A ⊗ₒ B).op).inv ≫ₐ
      (J.map f.op ≫ₐ (J.mul X.op Y.op).inv) ⊗ₐ (J.mul A.op B.op).inv ≫ₐ
      (tInterchange ..).hom ≫ₐ
      (J.mul X.op A.op).hom ⊗ₐ (J.mul Y.op B.op).hom := by
  rw [swim_op]
  unfold tInterchange
  strings [J]

theorem swim_square {X' Y' Z' : C} (x : Mor X X') (y : Mor Y Y') (z : Mor Z Z')
    (f' : Mor (X' ⊗ₒ Y') Z') (h : f ≫ₐ z = x ⊗ₐ y ≫ₐ f') :
    swim f A B ≫ₐ z ▷ₐ (A ⊗ₒ B) = x ▷ₐ A ⊗ₐ (y ▷ₐ B) ≫ₐ swim f' A B := by
  rw [swim_eq, swim_eq, Mor.seq_assoc, ← wr_seq, h]
  unfold tInterchange
  strings

end OAI.NumberTheory.Langlands.LatticeModifications.Tone
