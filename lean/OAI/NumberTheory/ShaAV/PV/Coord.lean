module
public import OAI.NumberTheory.ShaAV.PV.Basic

/-! # Normalized coordinates -/

@[expose] public section
noncomputable section
set_option autoImplicit false

theorem MvPolynomial.IsHomogeneous.eval_smul
    {ι R : Type*} [CommSemiring R] {P : MvPolynomial ι R} {d : ℕ} (h : P.IsHomogeneous d)
    (c : R) (u : ι → R) :
    P.eval (c • u) = c ^ d * P.eval u := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hvd : Finsupp.degree v = d := by rw [Finsupp.degree_eq_weight_one]; exact h (MvPolynomial.mem_support_iff.mp hv)
  change (∑ i ∈ v.support, v i) = d at hvd
  simp_rw [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hvd, mul_left_comm]

namespace SAV.PV

section

variable {ι : Type} [LinearOrder ι] {u v : ι → ℂ}

theorem Normalized.ne_zero (h : Normalized u) : u ≠ 0 := by
  rintro rfl
  obtain ⟨i, hi, -⟩ := h
  exact zero_ne_one hi

theorem Normalized.unique {i j : ι}
    (h : u i = 1 ∧ ∀ k < i, u k = 0)
    (k : u j = 1 ∧ ∀ k < j, u k = 0) : i = j := by
  rcases lt_trichotomy i j with h' | h' | h'

  · exact (one_ne_zero (h.1.symm.trans (k.2 _ h'))).elim
  · exact h'
  · exact (one_ne_zero (k.1.symm.trans (h.2 _ h'))).elim

theorem Normalized.ext (h : Normalized u) (k : Normalized v)
    (e : ∀ i j, u i * v j = u j * v i) : u = v := by
  obtain ⟨i, hi, i0⟩ := h
  obtain ⟨j, hj, j0⟩ := k
  have q : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · simpa [hi, hj, j0 _ h] using e i j
    · exact h
    · simpa [hi, hj, i0 _ h] using e i j
  subst j
  funext l
  simpa [hi, hj] using e l i

end

variable (X : PV)

@[simp] theorem coord_lead (x : X) : X.coord x (X.lead x) = 1 :=
  (X.normalized x).choose_spec.1

theorem coord_before (x : X) {i : X.ι} (h : i < X.lead x) : X.coord x i = 0 :=
  (X.normalized x).choose_spec.2 i h

theorem ext {x y : X}
    (e : ∀ i j, X.coord x i * X.coord y j = X.coord x j * X.coord y i) : x = y :=
  X.coord_injective ((X.normalized x).ext (X.normalized y) e)
