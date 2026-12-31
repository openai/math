module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Scaling rule for characteristic polynomial coefficients -/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Matrix
open _root_.Matrix

open Polynomial

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

public theorem charpoly_smul_coeff (M : Matrix n n R) (a : R) (i : ℕ) :
    (a • M).charpoly.coeff i = a ^ (Fintype.card n - i) * M.charpoly.coeff i := by
  nontriviality R
  by_cases hi : Fintype.card n < i
  · rw [coeff_eq_zero_of_natDegree_lt (by simpa using hi),
        coeff_eq_zero_of_natDegree_lt (by simpa using hi), mul_zero]
  let k := Fintype.card n - i
  have hk : k ≤ Fintype.card n := Nat.sub_le ..
  have he : Fintype.card n - k = i := by dsimp [k]; omega
  change _ = a ^ k * _
  rw [← he, charpoly_coeff_eq_sum_minors _ _ hk, charpoly_coeff_eq_sum_minors _ _ hk,
      mul_left_comm (a ^ k), Finset.mul_sum _ _ (a ^ k)]
  congr 1
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [submatrix_smul, Pi.smul_apply, Pi.smul_apply, det_smul, Fintype.card_coe, (Finset.mem_powersetCard.mp hs).2]

end OAI.NumberTheory.Langlands.Matrix
