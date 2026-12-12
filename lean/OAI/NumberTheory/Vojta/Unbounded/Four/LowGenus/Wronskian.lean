module

public import OAI.RingTheory.Derivation.Iterate
public import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Homogeneity of a differential Wronskian

Small lemma for use on genus-one curves. Reusing the `iteratedDerivation` and `iteratedDerivation_mul` API from
`OAI.RingTheory.Derivation.Iterate`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus

open OAI.RingTheory.Derivation

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
  (δ : Derivation k R R)
  {m : ℕ}

/-- Wronskian with first row the functions themselves. -/
def wr (f : Fin m → R) : R :=
  (Matrix.of fun i j : Fin m => iteratedDerivation δ i (f j)).det

open Finset in
theorem wr_scale (f : Fin m → R) (u : R) :
    wr δ (fun j => u * f j) = u ^ m * wr δ f := by
  let T := Matrix.of fun i j : Fin m =>
    (i.val.choose j.val : R) * iteratedDerivation δ (i.val - j.val) u
  have det : T.det = u ^ m := by
    rw [T.det_of_isLowerTriangular]
    · simp [T]
    · intro i j h
      simp [T, Nat.choose_eq_zero_of_lt (show i.val < j.val from h)]
  unfold wr
  rw [← det, ← Matrix.det_mul]
  apply congrArg Matrix.det
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_apply, T]
  rw [mul_comm u, iteratedDerivation_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun n =>
      (i.val.choose n : R) * iteratedDerivation δ (i.val - n) u * iteratedDerivation δ n (f j))]
  refine Eq.trans ?_ (sum_subset (range_mono i.isLt) ?_)
  · apply sum_congr rfl
    intro n _
    rw [mul_assoc, mul_comm (iteratedDerivation δ n _)]
  · intro n _ hn
    rw [mem_range, not_lt] at hn
    simp [Nat.choose_eq_zero_of_lt (show i.val < n from hn)]

end OAI.NumberTheory.Vojta.Unbounded.Four.LowGenus
