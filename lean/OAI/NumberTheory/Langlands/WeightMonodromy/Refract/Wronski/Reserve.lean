module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Vandermonde compression (two:p:rank)

Test the block diagonal matrix on vectors varying polynomially across
the sample; square minors selecting good blocks have nonzero determinant.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski

open Matrix

variable {S : Type} [CommRing S] {b n : ℕ}

/-- Block diagonal action on vector polynomials (degree < c), via evaluation. -/
def test (M : Fin n → Matrix (Fin b) (Fin b) S) (u : Fin n → S) (c : ℕ) :
    Matrix (Fin b × Fin n) (Fin b × Fin c) S :=
  of fun j k => M j.2 j.1 k.1 * (u j.2)^k.2.val

theorem map_test {T : Type} [CommRing T] (g : S →+* T)
    (M : Fin n → Matrix (Fin b) (Fin b) S) (u : Fin n → S) (c : ℕ) :
    (test M u c).map g = test (fun i => (M i).map g) (g ∘ u) c := by
  ext j k
  simp [test]

theorem test_factor (M : Fin n → Matrix (Fin b) (Fin b) S) (u : Fin n → S) (c : ℕ) :
    test M u c = blockDiagonal M * test (fun _ => 1) u c := by
  ext j k
  rw [mul_apply, Fintype.sum_prod_type]
  simp only [test, of_apply, blockDiagonal_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [one_apply, ite_mul, mul_ite]

private theorem test_det [IsDomain S] (M : Fin n → Matrix (Fin b) (Fin b) S)
    (h : ∀ i, (M i).det ≠ 0) (u : Fin n → S) (hu : Function.Injective u) :
    (test M u n).det ≠ 0 := by
  have eq : test (b := b) (fun _ => 1) u n =
      kroneckerMap (fun x y => x * y) 1 (vandermonde u) := by
    ext ⟨j, i⟩ ⟨k, l⟩
    simp only [test, of_apply, kronecker_apply, vandermonde_apply]
  rw [test_factor, eq, det_mul, det_blockDiagonal, det_kronecker, det_one, one_pow, one_mul]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => h i)
    (pow_ne_zero _ (det_vandermonde_ne_zero_iff.mpr hu))

theorem test_minor [IsDomain S] (M : Fin n → Matrix (Fin b) (Fin b) S)
    (u : Fin n → S) (hu : Function.Injective u)
    {c : ℕ} (e : Fin c → Fin n) (he : Function.Injective e) (h : ∀ i, (M (e i)).det ≠ 0) :
    ∃ f : Fin b × Fin c → Fin b × Fin n, ((test M u c).submatrix f id).det ≠ 0 :=
  ⟨Prod.map id e, test_det (M ∘ e) h (u ∘ e) (hu.comp he)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski
