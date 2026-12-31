module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Pi

/-!
# Matrix actions via algebra maps

For continuous scalar actions and their Hilbert realizations.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Via

variable {k A M : Type*} [CommSemiring k] [Semiring A] [Algebra k A]
  [AddCommMonoid M] [Module k M]

variable {i j l : Type*} [Fintype j]

/-- Apply a matrix with scalars acting via an algebra homomorphism. -/
def mv (a : A →ₐ[k] Module.End k M) (u : Matrix i j A) :
    (j → M) →ₗ[k] (i → M) where
  toFun x r := ∑ c, a (u r c) (x c)
  map_add' := by
    intro x y
    funext r
    simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' := by
    intro t x
    funext r
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]

variable (a : A →ₐ[k] Module.End k M)

theorem mv_apply (u : Matrix i j A) (x : j → M) (r) :
    mv a u x r = ∑ c, a (u r c) (x c) := rfl

@[simp]
theorem mv_one [DecidableEq j] (x : j → M) : mv a 1 x = x := by
  funext r
  rw [mv_apply, Finset.sum_eq_single r]
  · rw [Matrix.one_apply_eq, map_one]
    rfl
  · intro c _ ne; rw [Matrix.one_apply_ne ne.symm, map_zero]; rfl
  · simp

theorem mv_mul [Fintype l] (u : Matrix i j A) (v : Matrix j l A) (x : l → M) :
    mv a (u*v) x = mv a u (mv a v x) := by
  funext r
  simp only [mv_apply, Matrix.mul_apply, map_sum, map_mul, LinearMap.sum_apply,
    Module.End.mul_apply]
  rw [Finset.sum_comm]

theorem mv_add (u v : Matrix i j A) (x : j → M) :
    mv a (u+v) x = mv a u x + mv a v x := by
  funext r
  simp only [mv_apply, Pi.add_apply, Matrix.add_apply, map_add, LinearMap.add_apply,
    Finset.sum_add_distrib]

variable {N B : Type*} [AddCommMonoid N] [Module k N] [Semiring B] [Algebra k B]

theorem natural (b : B →ₐ[k] Module.End k N)
    (f : M →ₗ[k] N) (g : A → B) (h : ∀ z x, f (a z x) = b (g z) (f x))
    (u : Matrix i j A) (x : j → M) (r) :
    f (mv a u x r) = mv b (u.map g) (fun c => f (x c)) r := by
  simp only [mv_apply, map_sum, Matrix.map_apply, h]

theorem of_base (u : Matrix i j k) (x : j → M) (r) :
    mv a (u.map (algebraMap k A)) x r = ∑ c, u r c • x c := by
  simp only [mv_apply, Matrix.map_apply, AlgHom.commutes]
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Via
