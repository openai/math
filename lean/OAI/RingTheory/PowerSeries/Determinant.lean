module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Power series coefficients of determinants

By multilinearity one can split the coefficient index along either the rows
or the columns. Combining the two expansions computes the determinant of a
matrix of series from a column decomposition known only up to a fixed order.
-/

public section

namespace OAI.RingTheory.PowerSeries

open Finset _root_.PowerSeries

variable {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]

/-- Multilinearity, coefficient by columns. -/
lemma coeff_det_cols (M : Matrix ι ι R⟦X⟧) (n : ℕ) :
    coeff n M.det = ∑ b ∈ finsuppAntidiag univ n,
      (Matrix.of fun i j => coeff (b j) (M i j)).det := by
  simp only [Matrix.det_apply, Matrix.of_apply, map_sum, Units.smul_def, map_zsmul,
    coeff_prod, smul_sum]
  rw [sum_comm]

lemma coeff_det_rows (M : Matrix ι ι R⟦X⟧) (n : ℕ) :
    coeff n M.det = ∑ b ∈ finsuppAntidiag univ n,
      (Matrix.of fun i j => coeff (b i) (M i j)).det := by
  rw [← Matrix.det_transpose M, coeff_det_cols]
  exact sum_congr rfl fun b _ => Matrix.det_transpose _

lemma coeff_det_congr {M N : Matrix ι ι R⟦X⟧} {n : ℕ}
    (h : ∀ i j t, t ≤ n → coeff t (M i j) = coeff t (N i j)) :
    coeff n M.det = coeff n N.det := by
  rw [coeff_det_rows, coeff_det_rows]
  refine sum_congr rfl fun b hb => congrArg Matrix.det (Matrix.ext fun i j => h i j _ ?_)
  rw [← (mem_finsuppAntidiag.mp hb).1]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)

lemma det_split_cols {α : Type*} [Fintype α] (P : α → ι → ι → R) :
    (Matrix.of fun i j => ∑ a, P a i j).det =
      ∑ a : ι → α, (Matrix.of fun i j => P (a j) i j).det := by
  rw [← Matrix.det_transpose]
  let g (j : ι) (a : α) (i : ι) := P a i j
  calc
    _ = (Matrix.of fun j => ∑ a, g j a).det := by
      congr 1
      ext j i
      simp [g]
    _ = ∑ a : ι → α, (Matrix.of fun j => g j (a j)).det :=
      Matrix.detRowAlternating.toMultilinearMap.map_sum g
    _ = _ := sum_congr rfl fun a _ => Matrix.det_transpose _

/-- A two-stage determinant coefficient calculation: first split each
column as `∑ a, X^a * P a` up to the requested order; then take the
coefficients in rows of `P a`. -/
lemma coeff_det_split {M : Matrix ι ι R⟦X⟧} {n : ℕ}
    (P : Fin (n + 1) → ι → ι → R⟦X⟧)
    (h : ∀ i j t, t ≤ n → coeff t (M i j) = coeff t (∑ a, X ^ a.val * P a i j)) :
    coeff n M.det =
      ∑ a : ι → Fin (n + 1) with (∑ j, (a j : ℕ)) ≤ n,
        ∑ b ∈ finsuppAntidiag univ (n - ∑ j, (a j : ℕ)),
          (Matrix.of fun i j => coeff (b i) (P (a j) i j)).det := by
  rw [coeff_det_congr (N := Matrix.of fun i j => ∑ a, X ^ a.val * P a i j) h,
    det_split_cols (fun a i j => X ^ a.val * P a i j), map_sum, sum_filter]
  refine sum_congr rfl fun a _ => ?_
  have e := Matrix.det_mul_row (fun j => X ^ (a j).val) (Matrix.of fun i j => P (a j) i j)
  simp only [Matrix.of_apply] at e
  rw [e, prod_pow_eq_pow_sum, coeff_X_pow_mul', coeff_det_rows]
  simp only [Matrix.of_apply]

end OAI.RingTheory.PowerSeries
