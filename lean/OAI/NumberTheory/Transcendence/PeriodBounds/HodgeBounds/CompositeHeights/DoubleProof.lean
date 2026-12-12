module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Double
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.CompositeRecipe
public import OAI.Analysis.BlockShear

/-!
# The doubled matrix: proofs

Outside CR/TR. We change indices on the `Loop.triple` construction
(Schanuel). This also gives a way to estimate doubled
matrices etc., taking advantage of the PeriodRelations API.

In addition to adapting that API (all `stack` lemmas follow the
same pattern as `Loop.blocks`; likewise `double` via `Loop.triple`),
verification against the specific displayed formula in *Arithmetic estimates*.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights

open Matrix
open scoped Kronecker
open OAI.Analysis.BlockShear OAI.Analysis.TensorNorm

public section

variable {X Y R : Type}

local notation "Op" => Matrix (X × Y) (X × Y) R
local notation "DOp" => Matrix (X × Bool × Y) (X × Bool × Y) R

/-- Re-index, optionally interchanging the two halves in the process. -/
@[expose]
def shuffle (swap : Bool) (X Y : Type) : Fin 2 × X × Y ≃ X × Bool × Y where
  toFun
    | (i, x, y) => (x, if i = 0 then swap else !swap, y)
  invFun
    | (x, b, y) => ((if b = swap then 0 else 1), x, y)
  left_inv := by rintro ⟨i, x, y⟩; cases swap <;> fin_cases i <;> rfl
  right_inv := by rintro ⟨x, b, y⟩; cases swap <;> cases b <;> rfl

local notation "half" => shuffle false X Y
local notation "swapHalf" => shuffle true X Y

section
variable (A B C D : Matrix (X × Y) (X × Y) R)

lemma stack_blocks :
    stack A B C D = (blocks A B C D).reindex half half := by
  ext ⟨x, b, y⟩ ⟨x', b', y'⟩
  cases b <;> cases b' <;> rfl

lemma stack_blocks_swap :
    stack A B C D = (blocks D C B A).reindex swapHalf swapHalf := by
  ext ⟨x, b, y⟩ ⟨x', b', y'⟩
  cases b <;> cases b' <;> rfl

lemma stack_map {S : Type} (f : R → S) :
    (stack A B C D).map f = stack (A.map f) (B.map f) (C.map f) (D.map f) := by
  rw [stack_blocks, stack_blocks, ← OAI.Analysis.BlockShear.blocks_map]
  rfl

lemma stack_add [Add R] (E F G H : Op) :
    stack A B C D + stack E F G H = stack (A + E) (B + F) (C + G) (D + H) := by
  rw [stack_blocks, stack_blocks, stack_blocks, ← OAI.Analysis.BlockShear.blocks_add]
  rfl

lemma stack_mul [Semiring R] [Fintype X] [Fintype Y] (E F G H : Op) :
    stack A B C D * stack E F G H =
      stack (A * E + B * G) (A * F + B * H) (C * E + D * G) (C * F + D * H) := by
  rw [stack_blocks, stack_blocks, stack_blocks, ← OAI.Analysis.BlockShear.blocks_mul]
  simp [reindex, submatrix_mul_equiv]

lemma stack_one [Semiring R] [DecidableEq X] [DecidableEq Y] :
    (stack 1 0 0 1 : DOp) = 1 := by
  rw [stack_blocks, OAI.Analysis.BlockShear.blocks_one]
  simp [reindex]

end

variable [CommRing R] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

private lemma blocks_poly (A B : Op) :
    stack (A + A - A * B * A) (A * B - 1) (1 - B * A) B =
      (triple A B).val.reindex swapHalf swapHalf := by
  rw [OAI.Analysis.BlockShear.triple_val, stack_blocks_swap, sub_mul, one_mul, sub_sub_eq_add_sub]

lemma double_triple (A B : Op) :
    double A B =
      Units.map (reindexRingEquiv R swapHalf).toMulEquiv.toMonoidHom (triple A B) := by
  apply Units.ext
  simp only [double]
  rw [dite_eq_left, IsUnit.unit_spec, blocks_poly]
  · rfl
  · rw [blocks_poly]
    exact (triple A B).isUnit.map (reindexRingEquiv R swapHalf)

lemma double_val_triple (A B : Op) :
    (double A B).val = (triple A B).val.reindex swapHalf swapHalf := by
  rw [double_triple]
  rfl

lemma double_inv_triple (A B : Op) :
    ((double A B)⁻¹).val = ((triple A B)⁻¹).val.reindex swapHalf swapHalf := by
  rw [double_triple, ← map_inv]
  rfl

lemma double_eq (A B : Op) :
    (double A B).val = stack (A + A - A * B * A) (A * B - 1) (1 - B * A) B := by
  rw [blocks_poly, double_val_triple]

lemma det_double (A B : Op) :
    (double A B).val.det = 1 := by
  rw [double_val_triple, det_reindex_self, OAI.Analysis.BlockShear.triple_det]

lemma double_exact (A B : Op) (h : A * B = 1) (h' : B * A = 1) :
    (double A B).val = stack A 0 0 B := by
  rw [double_val_triple, OAI.Analysis.BlockShear.triple_exact A B h h', stack_blocks_swap]

lemma double_inv_exact (A B : Op) (h : A * B = 1) (h' : B * A = 1) :
    ((double A B)⁻¹).val = stack B 0 0 A := by
  rw [double_inv_triple, OAI.Analysis.BlockShear.triple_exact_inv A B h h', stack_blocks_swap]

lemma stack_upper_det (A : Op) : (stack 1 A 0 1).det = 1 := by
  rw [stack_blocks_swap, det_reindex_self]
  exact OAI.Analysis.BlockShear.lower_det A

lemma stack_lower_det (A : Op) : (stack 1 0 A 1).det = 1 := by
  rw [stack_blocks, det_reindex_self]
  exact OAI.Analysis.BlockShear.lower_det A

lemma stack_quarter_det : (stack 0 (-1) 1 0 : DOp).det = 1 := by
  rw [stack_blocks, det_reindex_self]
  exact OAI.Analysis.BlockShear.quarterTurn_det

lemma val_double (A B : Op) :
    (double A B).val =
      stack 1 A 0 1 * stack 1 0 (-B) 1 * stack 1 A 0 1 * stack 0 (-1) 1 0 := by
  simp [double_eq, stack_mul, sub_eq_add_neg, add_mul]
  rw [add_right_comm A, add_comm 1]

theorem doubleClaim : DoubleClaim := by
  intro X Y R _ _ _ _ _ A B
  exact ⟨val_double .., double_eq .., det_double .., stack_upper_det _,
    stack_lower_det _, stack_quarter_det, double_exact A B⟩

lemma double_inv_eq (A B : Op) :
    ((double A B)⁻¹).val = stack B (1 - B * A) (A * B - 1) (A + A - A * B * A) := by
  rw [double_inv_triple, stack_blocks_swap]
  rw [OAI.Analysis.BlockShear.triple_factor_inv, OAI.Analysis.BlockShear.shearStep_inv, OAI.Analysis.BlockShear.shearStep_inv]
  simp [OAI.Analysis.BlockShear.blocks_mul, sub_eq_add_neg, mul_add]
  rw [add_assoc, mul_assoc, add_comm (A + A), add_comm 1]

lemma double_map {S : Type} [CommRing S] (A B : Op) (f : R →+* S) :
    (double A B).val.map f = (double (A.map f) (B.map f)).val := by
  rw [double_val_triple, double_val_triple, ← OAI.Analysis.BlockShear.triple_map]
  rfl

lemma double_inv_map {S : Type} [CommRing S] (A B : Op) (f : R →+* S) :
    ((double A B)⁻¹).val.map f = ((double (A.map f) (B.map f))⁻¹).val := by
  rw [double_inv_triple, double_inv_triple, ← OAI.Analysis.BlockShear.triple_inv_map]
  rfl

lemma double_intertwine {A A' B B' P : Op} (h : A * P = P * A') (g : B * P = P * B') :
    (double A B).val * stack P 0 0 P = stack P 0 0 P * (double A' B').val := by
  rw [double_val_triple, stack_blocks_swap, double_val_triple, OAI.Analysis.BlockShear.blocks_diag]
  simp only [reindex_apply, submatrix_mul_equiv]
  rw [OAI.Analysis.BlockShear.triple_intertwine h g]

omit [Fintype X] [DecidableEq X] [Fintype Y] in
lemma stack_diag_tensor (P : Matrix X X R) :
    stack (P ⊗ₖ (1 : Matrix Y Y R)) 0 0 (P ⊗ₖ (1 : Matrix Y Y R)) =
      P ⊗ₖ (1 : Matrix (Bool × Y) (Bool × Y) R) := by
  ext ⟨x, b, y⟩ ⟨x', b', y'⟩
  cases b <;> cases b' <;> simp [stack, Matrix.one_apply]

variable {P : Leaves R} {n : ℕ}

omit [Fintype X] [DecidableEq X] in
lemma blocks_sum_single (A B C D : Matrix X X R) :
    blocks A B C D =
      ((single 0 0 1 ⊗ₖ A) + (single 0 1 1 ⊗ₖ B)) +
      ((single 1 0 1 ⊗ₖ C) + (single 1 1 1 ⊗ₖ D)) := by
  -- As in PeriodRelations Loop.lower_single.
  ext ⟨i, x⟩ ⟨j, y⟩
  fin_cases i <;> fin_cases j <;>
    norm_num [OAI.Analysis.BlockShear.blocks_00, OAI.Analysis.BlockShear.blocks_01, OAI.Analysis.BlockShear.blocks_10, OAI.Analysis.BlockShear.blocks_11, Matrix.single]

lemma Knot.stack {A B C D : Op}
    (a : Knot P n A) (b : Knot P n B) (c : Knot P n C) (d : Knot P n D) :
    Knot P (n + 4) (stack A B C D) := by
  rw [stack_blocks, blocks_sum_single]
  exact .reindex _ (.add
    (.add (.kron (.single ..) a) (.kron (.single ..) b))
    (.add (.kron (.single ..) c) (.kron (.single ..) d)))

lemma splice_double {A B : Op} (a : Knot P n A) (b : Knot P n B) :
    Splice P (n + 8) (double A B) := by
  have tl : Knot P (n + 4) (A + A - A * B * A) := by
    rw [sub_eq_add_neg]
    exact (a.add a).succ.succ.add (((a.mul b).mul a.succ).neg)
  have tr : Knot P (n + 4) (A * B - 1) := by
    rw [sub_eq_add_neg]
    exact (a.mul b).succ.succ.add Knot.one.neg
  have bl : Knot P (n + 4) (1 - B * A) := by
    rw [sub_eq_add_neg]
    exact Knot.one.add ((b.mul a).succ.neg)
  have br := b.mono (Nat.le_add_right _ 4)
  rw [Splice, double_eq, double_inv_eq]
  exact ⟨tl.stack tr bl br, br.stack bl tr tl⟩

end

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights
