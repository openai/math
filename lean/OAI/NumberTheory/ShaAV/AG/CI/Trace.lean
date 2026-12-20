module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.MvPolynomial.Ideal

/-!
# Stable diagonal determinant

An elementary residue-style calculation used for a linear degree bound.
Over a commutative ring let `x` be a tuple of elements, `X` formal variables.
Write `Xᵢ^(n+1)` as a matrix times `(Xⱼ - xⱼ)`. The determinant, modulo the
ideal `(Xᵢ^(n+1))`, kills each `Xⱼ - xⱼ`; and its coefficient at multi-index
`(n,...,n)` is a unit.
-/

@[expose] public section
noncomputable section

namespace SAV.CI

open MvPolynomial Matrix

variable {σ R : Type*} [Fintype σ] [CommRing R]

/-- Constant multi-index. -/
def box (n : ℕ) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => n)

@[simp] lemma box_apply (n : ℕ) (i : σ) : box n i = n := by simp [box]

lemma degree_box (n : ℕ) : (box n : σ →₀ ℕ).degree = Fintype.card σ * n := by
  simp [Finsupp.degree_eq_sum]

omit [Fintype σ] in
private lemma coeff_pow_mul_eq_zero {d : σ →₀ ℕ} {i : σ} {a : ℕ}
    (h : d i < a) (p : MvPolynomial σ R) : (X i ^ a * p).coeff d = 0 := by
  classical
  rw [X_pow_eq_monomial, coeff_monomial_mul']
  split
  · rename_i hle
    have := hle i
    simp only [Finsupp.single_eq_same] at this
    exact False.elim (not_le.mpr h this)
  · rfl

variable [DecidableEq σ]

lemma adj_mul_expand (M : Matrix σ σ R) (v : σ → R) (i : σ) :
    v i * M.det = ∑ j, (M j ⬝ᵥ v) * M.adjugate i j := by
  have h := mulVec_mulVec v M.adjugate M
  rw [adjugate_mul, smul_mulVec, one_mulVec] at h
  have hii := congrFun h.symm i
  rw [Pi.smul_apply, smul_eq_mul] at hii
  rw [mul_comm, hii]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma coeff_box_update {n : ℕ} {M : Matrix σ σ (MvPolynomial σ R)}
    (hM : ∀ i, M i ⬝ᵥ X = X i ^ (n + 1)) (i : σ) {v : σ → MvPolynomial σ R}
    (hv : v ⬝ᵥ X = X i ^ (n + 1)) :
    (M.updateRow i v).det.coeff (box n) = M.det.coeff (box n) := by
  rw [← sub_add_cancel v (M i), det_updateRow_add, updateRow_eq_self, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  suffices (M.updateRow i (v - M i)).det.coeff (box n) = 0 by rw [this, zero_add]
  rw [← coeff_X_mul _ i, adj_mul_expand, coeff_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h : j = i
  · subst j
    rw [updateRow_self, sub_dotProduct, hM, hv, sub_self, zero_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  · rw [updateRow_ne h, hM]
    exact coeff_pow_mul_eq_zero (by simp [h]) _

private lemma coeff_box_same {n : ℕ} {D : Matrix σ σ (MvPolynomial σ R)}
    (hD : ∀ i, D i ⬝ᵥ X = X i ^ (n + 1)) (s : Finset σ)
    {M : Matrix σ σ (MvPolynomial σ R)}
    (hM : ∀ i, M i ⬝ᵥ X = X i ^ (n + 1)) (he : ∀ i ∉ s, M i = D i) :
    M.det.coeff (box n) = D.det.coeff (box n) := by
  induction s using Finset.induction_on generalizing M with
  | empty =>
    rw [show M = D from Matrix.ext fun i _ => congrFun (he i (by simp)) _]
  | @insert i s _ ih =>
    rw [← coeff_box_update hM i (hD i)]
    apply ih
    · intro j
      by_cases h : j = i
      · rw [h, updateRow_self, hD]
      · rw [updateRow_ne h, hM]
    · intro j hj
      by_cases h : j = i
      · rw [h, updateRow_self]
      · rw [updateRow_ne h, he j (by simp [h, hj])]

/-- Transformation identity at the origin. -/
lemma coeff_box_eq_one {n : ℕ} {M : Matrix σ σ (MvPolynomial σ R)}
    (hM : ∀ i, M i ⬝ᵥ X = X i ^ (n + 1)) : M.det.coeff (box n) = 1 := by
  let D : Matrix σ σ (MvPolynomial σ R) := diagonal (fun i => X i ^ n)
  have hD (i) : D i ⬝ᵥ X = X i ^ (n + 1) := by
    simp [D, dotProduct, diagonal_apply, pow_succ]
  have e : D.det = monomial (box n) 1 := by
    simp [D, monomial_eq, Finsupp.prod_fintype]
  rw [coeff_box_same hD Finset.univ hM (by simp), e]
  simp

lemma coeff_box_isUnit {n : ℕ} {M : Matrix σ σ (MvPolynomial σ R)} {x : σ → R}
    (hM : ∀ i, M i ⬝ᵥ (X - C ∘ x) = X i ^ (n + 1)) : IsUnit (M.det.coeff (box n)) := by
  rw [← Ideal.span_singleton_eq_top]
  by_contra h
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ h
  have hx0 (i) : x i ^ (n + 1) = 0 := by
    have hi := congrArg (eval x) (hM i)
    simpa [dotProduct] using hi.symm
  let f := Ideal.Quotient.mk m
  have hx (i) : f (x i) = 0 := by
    have hxi := congrArg f (hx0 i)
    rw [map_pow, map_zero] at hxi
    by_contra hi
    exact pow_ne_zero _ hi hxi
  have hc : f (M.det.coeff (box n)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span rfl))
  rw [← coeff_map, RingHom.map_det] at hc
  have hh : ∀ i, (MvPolynomial.map f).mapMatrix M i ⬝ᵥ X = X i ^ (n + 1) := by
    intro i
    have hi := congrArg (MvPolynomial.map f) (hM i)
    have e : (MvPolynomial.map f) ∘ (X - C ∘ x) = X := by
      ext i : 1
      simp [hx]
    rw [RingHom.map_dotProduct, e, map_pow, map_X] at hi
    exact hi
  rw [coeff_box_eq_one hh] at hc
  exact one_ne_zero hc

/-- Coefficient extraction against the determinant computes evaluation up to
one unit independent of the polynomial. -/
lemma coeff_mul_det {n : ℕ} {M : Matrix σ σ (MvPolynomial σ R)} {x : σ → R}
    (hM : ∀ i, M i ⬝ᵥ (X - C ∘ x) = X i ^ (n + 1)) (p : MvPolynomial σ R) :
    (p * M.det).coeff (box n) = eval x p * M.det.coeff (box n) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [coeff_C_mul, eval_C]
  | add p q hp hq => rw [add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, eval_add, add_mul]
  | mul_X p i hp =>
    have h : (((X - C ∘ x : σ → MvPolynomial σ R) i * M.det) * p).coeff (box n) = 0 := by
      rw [adj_mul_expand, Finset.sum_mul, coeff_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [hM, mul_assoc]
      exact coeff_pow_mul_eq_zero (by simp) _
    change (((X i - C (x i)) * M.det) * p).coeff (box n) = 0 at h
    rw [mul_assoc, mul_comm M.det p, sub_mul, coeff_sub, coeff_C_mul, hp, sub_eq_zero] at h
    rw [mul_comm p (X i), mul_assoc, h, eval_mul, eval_X, mul_assoc]

private lemma det_mem (I : Ideal R) (M : Matrix σ σ R) (h : ∀ i j, M i j ∈ I) :
    M.det ∈ I ^ Fintype.card σ := by
  rw [det_apply']
  refine Ideal.sum_mem _ fun τ _ => ?_
  have hh : ∏ i, M (τ i) i ∈ I ^ Fintype.card σ := by
    simpa using Ideal.prod_mem_prod (fun i (_ : i ∈ Finset.univ) => h (τ i) i)
  exact Ideal.mul_mem_left _ _ hh

lemma eval_eq_zero {n d m : ℕ} {M : Matrix σ σ (MvPolynomial σ R)} {x : σ → R}
    (hM : ∀ i, M i ⬝ᵥ (X - C ∘ x) = X i ^ (n + 1))
    (hd : ∀ i j, M i j ∈ idealOfVars σ R ^ d)
    (hm : Fintype.card σ * n < m + d * Fintype.card σ)
    {p : MvPolynomial σ R} (hp : p ∈ idealOfVars σ R ^ m) :
    eval x p = 0 := by
  have hmem := Ideal.mul_mem_mul hp (det_mem _ M hd)
  rw [← pow_mul, ← pow_add] at hmem
  have hh := (mem_pow_idealOfVars_iff' _ _).mp hmem (box n) (by rwa [degree_box])
  rw [coeff_mul_det hM] at hh
  exact (coeff_box_isUnit hM).mul_left_eq_zero.mp hh

end SAV.CI
