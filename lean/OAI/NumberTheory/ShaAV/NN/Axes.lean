module

public import OAI.NumberTheory.ShaAV.NN.Space

/-!
# Powers of the span of affine coordinates
-/

public section
set_option autoImplicit false

namespace SAV.NN

open MvPowerSeries

section
variable {σ K : Type*} [CommRing K]

theorem coe_mem_axes_pow {P : MvPolynomial σ K} {n : ℕ} (hP : P.IsHomogeneous n) :
    (P : MvPowerSeries σ K) ∈ axes σ K ^ n := by
  let φ : MvPolynomial σ K →ₐ[K] MvPowerSeries σ K :=
    MvPolynomial.coeToMvPowerSeries.algHom K
  have hφ (Q : MvPolynomial σ K) : φ Q = Q := by
    simp [φ, MvPolynomial.coeToMvPowerSeries.algHom_apply]
  have h : (MvPolynomial.homogeneousSubmodule σ K n).map φ.toLinearMap ≤ axes σ K ^ n := by
    rw [← MvPolynomial.homogeneousSubmodule_one_pow, Submodule.map_pow]
    apply pow_le_pow_left'
    rw [MvPolynomial.homogeneousSubmodule_one_eq_span_X, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    change φ _ ∈ _
    rw [hφ, MvPolynomial.coe_X]
    exact X_mem_axes i
  exact h ⟨P, hP, hφ P⟩

theorem monomial_mem_axes_pow {α : σ →₀ ℕ} {n : ℕ} (h : α.degree ≤ n) (c : K) :
    monomial α c ∈ axes σ K ^ n := by
  rw [← MvPolynomial.coe_monomial]
  exact pow_le_pow_right' (a := axes σ K) (Submodule.one_le.mpr one_mem_axes) h
    (coe_mem_axes_pow (MvPolynomial.isHomogeneous_monomial c rfl))

theorem axes_pow (n : ℕ) :
    axes σ K ^ n = space (fun α : {α : σ →₀ ℕ // α.degree ≤ n} =>
      monomial α.val (1 : K)) := by
  refine le_antisymm ?_ (space_le.mpr fun α => monomial_mem_axes_pow α.property _)
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    exact Submodule.subset_span ⟨⟨0, by simp⟩, monomial_zero_one⟩
  | succ n ih =>
    rw [pow_succ]
    apply (mul_le_mul' ih le_rfl).trans
    rw [axes, space_mul, space_le]
    rintro ⟨α, _ | i⟩
    · refine Submodule.subset_span ⟨⟨α.val, Nat.le_succ_of_le α.property⟩, ?_⟩
      exact (mul_one _).symm
    · have h : (α.val + Finsupp.single i 1).degree ≤ n + 1 := by
        rw [map_add, Finsupp.degree_single]
        exact Nat.succ_le_succ α.property
      change monomial _ (1 : K) * X i ∈ _
      rw [X_def, monomial_mul_monomial, mul_one]
      exact Submodule.subset_span ⟨⟨_, h⟩, rfl⟩

end

theorem finrank_axes_pow_eq_card (σ K : Type*) [Finite σ] [Field K] (n : ℕ) :
    Module.finrank K ↥(axes σ K ^ n) = Nat.card {α : σ →₀ ℕ // α.degree ≤ n} := by
  letI : Fintype {α : σ →₀ ℕ // α.degree ≤ n} := (Finsupp.finite_of_degree_le n).fintype
  rw [axes_pow, Nat.card_eq_fintype_card, space]
  apply finrank_span_eq_card
  rw [Fintype.linearIndependent_iff]
  intro g hg α
  have := congrArg (coeff α.val) hg
  rw [map_sum, Finset.sum_eq_single α] at this
  · simpa only [map_smul, coeff_monomial_same, smul_eq_mul, mul_one, map_zero] using this
  · intro β _ hne
    rw [map_smul, coeff_monomial_ne (fun he => hne (Subtype.ext he.symm)), smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

end SAV.NN
