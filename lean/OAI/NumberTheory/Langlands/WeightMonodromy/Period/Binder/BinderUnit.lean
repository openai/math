module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Binder
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Matrix softness
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Binder

private lemma mat_unit {I R S : Type*} [Fintype I] [DecidableEq I] [CommRing R] [Ring S]
    (f : R →+* S) (x : Matrix I I R) (h : IsUnit (f x.det)) :
    IsUnit (x.map f) := by
  have hs : IsUnit ((x.det • (1 : Matrix I I R)).map f) := by
    convert h.map (Matrix.scalar I) using 1
    ext i j
    simp [Matrix.one_apply, Matrix.scalar, Matrix.diagonal_apply]
    split <;> simp
  have l : IsUnit (x.adjugate.map f * x.map f) := by
    rw [← Matrix.map_mul, Matrix.adjugate_mul]
    exact hs
  have r : IsUnit (x.map f * x.adjugate.map f) := by
    rw [← Matrix.map_mul, Matrix.mul_adjugate]
    exact hs
  obtain ⟨y,e⟩ := r.exists_right_inv
  obtain ⟨z,g⟩ := l.exists_left_inv
  rw [mul_assoc] at e; rw [← mul_assoc] at g
  exact isUnit_iff_exists_and_exists.mpr ⟨⟨_,e⟩,_,g⟩

lemma matSoft {r : Run} {M : ℕ → Type} {a : ℕ → ℝ} {R : Type} [Ring R]
    (b : Binder r M a R) {I : Type} [Fintype I] [DecidableEq I] {x : Matrix I I r.Stripe}
    (h : Run.Stripe.Soft r a x.det) : IsUnit (x.map b.stripe) :=
  mat_unit b.stripe x (b.soft h)

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Binder
