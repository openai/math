module

public import OAI.NumberTheory.Langlands.FRep.Defs
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.Basic
import Mathlib.Algebra.Exact.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-!
# Characteristic polynomials in exact sequences
-/

public section

namespace OAI.NumberTheory.Langlands.LinearMap
open _root_.LinearMap

variable {k M N P : Type*} [Field k]
  [AddCommGroup M] [Module k M] [FiniteDimensional k M]
  [AddCommGroup N] [Module k N] [FiniteDimensional k N]
  [AddCommGroup P] [Module k P] [FiniteDimensional k P]

theorem charpoly_prod_of_inl
    (A : Module.End k M) (B : Module.End k (M × P)) (C : Module.End k P)
    (hi : ∀ x, B (x, 0) = (A x, 0)) (hp : ∀ z, (B (0, z)).2 = C z) :
    B.charpoly = A.charpoly * C.charpoly := by
  let a := Module.finBasis k M
  let c := Module.finBasis k P
  let b := a.prod c
  let r := fst k M P ∘ₗ B ∘ₗ inr k M P
  have : toMatrix b b B =
      Matrix.fromBlocks (toMatrix a a A) (toMatrix c a r) 0 (toMatrix c c C) := by
    ext (i|i) (j|j) <;> simp [b, toMatrix_apply, hi, hp, r]
  rw [← charpoly_toMatrix B b, this, Matrix.charpoly_fromBlocks_zero₂₁,
    charpoly_toMatrix, charpoly_toMatrix]

theorem charpoly_of_exact
    (A : Module.End k M) (B : Module.End k N) (C : Module.End k P)
    (i : M →ₗ[k] N) (p : N →ₗ[k] P) (hi : Function.Injective i)
    (hp : Function.Surjective p) (he : Function.Exact i p)
    (hA : ∀ x, i (A x) = B (i x)) (hB : ∀ y, p (B y) = C (p y)) :
    B.charpoly = A.charpoly * C.charpoly := by
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (range_eq_top.mpr hp)
  obtain ⟨e, rfl, rfl⟩ := he.splitSurjectiveEquiv hi ⟨s, hs⟩
  rw [← e.charpoly_conj]
  apply charpoly_prod_of_inl
  · intro x
    apply e.symm.injective
    exact (e.symm_apply_apply _).trans (hA x).symm
  · intro z
    simpa using hB (e.symm (0, z))

end OAI.NumberTheory.Langlands.LinearMap

namespace OAI.NumberTheory.Langlands.FRep.SES

variable {k : Type} [Field k] {G : Type*} [Group G] {X Y Z : FRep k G}

theorem charpoly (h : X.SES Y Z) (g : G) :
    Y.charpoly g = X.charpoly g * Z.charpoly g := by
  obtain ⟨i, p, h⟩ := h
  exact LinearMap.charpoly_of_exact _ _ _ i.toLinearMap p.toLinearMap
    h.injective h.surjective h.exact (i.isIntertwining _ _ g) (p.isIntertwining _ _ g)

theorem euler (h : X.SES Y Z) (g : G) : Y.euler g = X.euler g * Z.euler g := by
  unfold FRep.euler
  rw [h.charpoly, Polynomial.reverse_mul_of_domain]

theorem roots (h : X.SES Y Z) (g : G) : Y.roots g = X.roots g + Z.roots g := by
  unfold FRep.roots
  rw [h.charpoly, Polynomial.roots_mul]
  rw [← h.charpoly]
  exact (Y.charpoly_monic g).ne_zero

theorem det (h : X.SES Y Z) : Y.det = X.det * Z.det := by
  rw [← X.det_prod]
  ext g
  rw [det_eq_sign_coeff_charpoly, det_eq_sign_coeff_charpoly,
    ← Y.natDegree_charpoly g, h.charpoly, ← X.charpoly_prod, natDegree_charpoly]

end OAI.NumberTheory.Langlands.FRep.SES
