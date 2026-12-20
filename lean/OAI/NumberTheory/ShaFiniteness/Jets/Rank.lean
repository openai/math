module
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! Matrix rank utilities (including `Glaze.rk_add` for arbitrary fields). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open Matrix Classical

variable {ι K L : Type*} [Fintype ι] [Field K] [Field L]

private lemma rank_eq (A : Matrix ι ι K) : (A.rank : Cardinal) = (Matrix.toLin' A).rank :=
  Module.finrank_eq_rank _ _

lemma rank_add (A B : Matrix ι ι K) : (A+B).rank ≤ A.rank + B.rank := by
  simpa only [← map_add, ← rank_eq, ← Nat.cast_add, Nat.cast_le] using
    LinearMap.rank_add_le (Matrix.toLin' A) (Matrix.toLin' B)

lemma rank_sum {α : Type*} (s : Finset α) (A : α → Matrix ι ι K) :
    (∑ i ∈ s, A i).rank ≤ ∑ i ∈ s, (A i).rank := by
  simpa only [← map_sum, ← rank_eq, ← Nat.cast_sum, Nat.cast_le] using
    LinearMap.rank_finsetSum_le s (fun i => Matrix.toLin' (A i))

lemma rank_scalar (c : K) (A : Matrix ι ι K) : (c • A).rank ≤ A.rank := by
  simpa using rank_mul_le_right (c • (1 : Matrix ι ι K)) A

open Matrix.TransvectionStruct in
lemma rank_map (f : K →+* L) (M : Matrix ι ι K) : (M.map f).rank = M.rank := by
  obtain ⟨l,r,d,h⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have a (l : List (TransvectionStruct ι K)) : IsUnit (l.map toMatrix).prod.det := by
    rw [det_toMatrix_prod]; exact isUnit_one
  have b (l : List (TransvectionStruct ι K)) : IsUnit ((l.map toMatrix).prod.map f).det := by
    change IsUnit (f.mapMatrix (l.map toMatrix).prod).det
    rw [← f.map_det]
    exact (a l).map f
  have e : (diagonal d).map f = diagonal (fun i => f (d i)) := by
    ext i j; simp [diagonal_apply, apply_ite f]
  rw [h, rank_mul_eq_left_of_isUnit_det _ _ (a r), rank_mul_eq_right_of_isUnit_det _ _ (a l),
    Matrix.map_mul, Matrix.map_mul, rank_mul_eq_left_of_isUnit_det _ _ (b r),
    rank_mul_eq_right_of_isUnit_det _ _ (b l), e, rank_diagonal, rank_diagonal]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp)

lemma rank_rows {α : Type*} [Fintype α] (row : ι → α) (A : α → Matrix ι ι K) :
    (Matrix.of fun i j => A (row i) i j).rank ≤ ∑ a, (A a).rank := by
  let D (a : α) := diagonal (fun i => if row i = a then (1:K) else 0)
  have : (Matrix.of fun i j => A (row i) i j) = ∑ a, D a * A a := by
    ext; simp [Matrix.sum_apply,D]
  rw [this]
  exact (rank_sum ..).trans (Finset.sum_le_sum fun _ _ => rank_mul_le_right ..)

lemma rank_same_rows (A B : Matrix ι ι K) (s : Finset ι)
    (h : ∀ i ∉ s, ∀ j, A i j = B i j) : A.rank ≤ s.card + B.rank := by
  let d i := if i ∈ s then (1:K) else 0
  have : A = diagonal d * (A-B) + B := by
    ext i j
    by_cases hi : i ∈ s
    · simp [d,hi]
    · simp [d,hi,h i hi]
  rw [this]
  apply (rank_add ..).trans
  apply Nat.add_le_add_right
  apply (rank_mul_le_left ..).trans
  rw [rank_diagonal, ← Fintype.card_coe]
  exact (Fintype.card_congr (Equiv.subtypeEquivRight fun _ => by simp [d])).le

end OAI.NumberTheory.ShaFiniteness.Jets
