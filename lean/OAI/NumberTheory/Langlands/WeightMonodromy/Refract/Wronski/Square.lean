module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Rank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Wronskian rows extend to a basis (two:p:rank)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski

open Matrix

variable {S : Type} [CommRing S]

theorem map_wr {T : Type} [CommRing T] (g : S →+* T) (b r : ℕ) (u : S) :
    (wr b r u).map g = wr b r (g u) := by
  ext j i
  simp [wr]

theorem det_wr (r : ℕ) (u : S) :
    (wr r r u).det = 1 := by
  have triangular : (wr r r u).BlockTriangular id := by
    intro i j h
    have lt : j.val < i.val := h
    simp [wr, Nat.choose_eq_zero_of_lt lt]
  rw [det_of_isUpperTriangular triangular]
  simp [wr]

theorem full_wr {b r : ℕ} (h : b ≤ r) (u : S) : Full (wr b r u) := by
  let e := Fin.castLEEmb h
  refine ⟨(wr r r u).adjugate.submatrix id e, ?_⟩
  have eq := submatrix_mul_equiv (wr r r u) (wr r r u).adjugate e (Equiv.refl _) e
  rw [mul_adjugate, det_wr, one_smul, submatrix_one _ e.injective] at eq
  exact eq

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Wronski
