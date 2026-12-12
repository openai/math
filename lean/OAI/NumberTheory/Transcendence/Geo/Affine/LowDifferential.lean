module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient

public import OAI.NumberTheory.Transcendence.Geo.Affine.Low
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Tactic.LinearCombination

/-! # Small images give small differential rank

For a morphism with low-dimensional image from a smooth affine
over a field in characteristic zero, the pullback of a product
of global differentials vanishes in degrees higher than the
image dimension bound.

Uses an elementary Cramer-rule argument: on a reduced ring with
torsionfree additive group, an integral polynomial relation kills
any alternating differential in the corresponding variables.
-/

public section

namespace OAI.NumberTheory.Transcendence.Affine

open MvPolynomial

variable {ι : Type*}

/-- The only predicates on integral polynomials closed under
partial derivatives and avoiding nonzero constants are supported
at zero. -/
private lemma stable (P : MvPolynomial ι ℤ → Prop)
    (hc : ∀ z, P (C z) → z = 0)
    (hd : ∀ p, P p → ∀ i, P (pderiv i p)) (p) (hp : P p) : p = 0 := by
  classical
  suffices ∀ n p, P p →
      (∀ m, n ≤ Finsupp.sum m (fun _ k => k) → coeff m p = 0) → p = 0 by
    apply this (totalDegree p + 1) p hp
    intro m hm
    by_contra h
    exact (Nat.not_succ_le_self _) (hm.trans (le_totalDegree (mem_support_iff.mpr h)))
  intro n
  induction n with
  | zero =>
    intro p hp H
    ext m
    simpa using H m (Nat.zero_le _)
  | succ n ih =>
    intro p hp H
    have derivCoeff (i : ι) (m : ι →₀ ℕ) :
        coeff m (pderiv i p) = coeff (m + Finsupp.single i 1) p * (m i + 1) :=
      coeff_pderiv p m
    have dp (i : ι) : pderiv i p = 0 := by
      apply ih _ (hd p hp i)
      intro m hm
      rw [derivCoeff, H, zero_mul]
      simpa [Finsupp.sum_add_index'] using Nat.add_le_add_right hm 1
    let z := coeff 0 p
    have e : p = C z := by
      ext m
      by_cases hm : m = 0
      · rw [hm, coeff_C, ite_eq_left rfl]
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
        by_contra! h
        exact hm (Finsupp.ext h)
      rw [coeff_C, ite_eq_right (Ne.symm hm)]
      have he := congrArg (coeff (m - Finsupp.single i 1)) (dp i)
      rw [derivCoeff, Finsupp.sub_add_single_one_cancel hi, coeff_zero_apply] at he
      exact (mul_eq_zero.mp he).resolve_right (by omega)
    rw [e] at hp
    rw [e, hc _ hp, map_zero]

variable {A : Type*} [CommRing A]

private lemma deriv_aeval (x : ι → A)
    (D : A →+ A) (deriv : ∀ a b, D (a*b) = a * D b + b * D a)
    (i : ι) (h : ∀ j ≠ i, D (x j) = 0) (p : MvPolynomial ι ℤ) :
    D (aeval x p) = D (x i) * aeval x (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    have h₁ : D 1 = 0 := by simpa using deriv 1 1
    have hz : D ↑z = 0 := by rw [← zsmul_one, map_zsmul, h₁, smul_zero]
    rw [pderiv_C, map_zero, mul_zero]
    simpa using hz
  | add _ _ hp hq => rw [map_add, map_add, map_add, map_add, hp, hq, mul_add]
  | mul_X p j hp =>
    rw [map_mul, deriv, hp, pderiv_mul, map_add, map_mul, map_mul, aeval_X]
    obtain rfl | hj := eq_or_ne j i
    · rw [pderiv_X_self, map_one]
      ring
    · rw [h j hj, pderiv_X_of_ne hj, map_zero]
      ring

variable [IsReduced A]

private lemma deriv_ann (D : A →+ A) (deriv : ∀ a b, D (a*b) = a * D b + b * D a)
    {a b : A} (h : a*b = 0) : D a * b = 0 := by
  have hd := deriv a b
  rw [h, map_zero] at hd
  apply IsNilpotent.eq_zero
  use 2
  linear_combination -(D a * b) * hd - (D a * D b) * h

variable {M N : Type*} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

/-- Polynomial dependence forces vanishing of alternating differentials. -/
lemma alternating_deriv_eq_zero [Module.Projective A N]
    (char : ∀ (z : ℤ) (a : A), (z : A) * a = 0 → a ≠ 0 → z = 0)
    (d : A →+ M) (deriv : ∀ a b, d (a*b) = a • d b + b • d a)
    (ω : M [⋀^ι]→ₗ[A] N) (x : ι → A)
    {p : MvPolynomial ι ℤ} (hp : p ≠ 0) (h : aeval x p = 0) :
    ω (d ∘ x) = 0 := by
  classical
  apply Module.eval_apply_injective A
  apply LinearMap.ext
  intro φ
  let w := φ (ω (d ∘ x))
  change w = φ 0
  rw [map_zero]
  by_contra hw
  apply hp
  refine stable (fun p => aeval x p * w = 0) ?_ ?_ p (by rw [h, zero_mul])
  · intro z hz
    exact char z w (by simpa using hz) hw
  intro q hq i
  let f := φ.comp (ω.toMultilinearMap.toLinearMap (d ∘ x) i)
  let D := f.toAddMonoidHom.comp d
  have hD (a b : A) : D (a*b) = a * D b + b * D a := by
    change f (d _) = _
    rw [deriv, map_add, map_smul, map_smul]
    rfl
  have hii : D (x i) = w := by
    change φ (ω (Function.update (d ∘ x) i ((d ∘ x) i))) = _
    rw [Function.update_eq_self]
  have hji (j : ι) (ne : j ≠ i) : D (x j) = 0 := by
    change φ (ω (Function.update (d ∘ x) i ((d ∘ x) j))) = _
    rw [ω.map_eq_zero_of_eq _ (by simp [ne]) ne, map_zero]
  have e := deriv_ann D hD hq
  rw [deriv_aeval x D hD i hji, hii] at e
  apply IsNilpotent.eq_zero
  exact ⟨2, by linear_combination aeval x (pderiv i q) * e⟩

end OAI.NumberTheory.Transcendence.Affine

open CategoryTheory

namespace AlgebraicGeometry.Scheme

universe u
variable {k : Type*} [Field k] [CharZero k]
variable {X Y : Scheme.{u}} {s : Set X} {n : ℤ}

lemma Low.alternating_deriv_eq_zero
    {M N : Type*} [AddCommGroup M] [Module Γ(Y, ⊤) M]
    [AddCommGroup N] [Module Γ(Y, ⊤) N] [Module.Projective Γ(Y, ⊤) N]
    (h : X.Low s n) [IsReduced Y] (char : k →+* Γ(Y, ⊤))
    (f : Y ⟶ X) (hf : ∀ y, f y ∈ s)
    (d : Γ(Y, ⊤) →+ M) (deriv : ∀ a b, d (a*b) = a • d b + b • d a)
    {m : ℕ} (hm : n < m) (ω : M [⋀^Fin m]→ₗ[Γ(Y, ⊤)] N)
    (x : Fin m → Γ(X, ⊤)) :
    ω (fun i => d (f.appTop (x i))) = 0 := by
  obtain ⟨p, hp, hzero⟩ := h.relation f hf hm x
  refine OAI.NumberTheory.Transcendence.Affine.alternating_deriv_eq_zero ?_ d deriv ω _ hp hzero
  intro z a e ha
  by_contra hz
  have hu := (isUnit_iff_ne_zero.mpr (Int.cast_ne_zero (α := k) |>.mpr hz)).map char
  rw [map_intCast] at hu
  exact ha (hu.mul_right_eq_zero.mp e)

end AlgebraicGeometry.Scheme
