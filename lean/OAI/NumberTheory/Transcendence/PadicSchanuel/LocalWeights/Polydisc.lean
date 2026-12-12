module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixLaws
import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.GaussianWidth
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.RootGrid

/-!
# A disk estimate by averaging on roots of unity

For an affine family, the thermal price at zero is bounded by the
prices on the unit circle. Fourier inversion extracts its constant
term from a number of samples growing only polynomially with the
tensor power, so the sampling cost disappears in the limit.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open Tensor Tensor.Flat UltrametricAbsoluteValue

variable [UltrametricAbsoluteValue ℂ] {A : Type}

-- Similar adjacent-orders trick to Laurent.Fourier.
private lemma grid (n : ℕ) : ∃ m : ℕ, n < m ∧ m ≤ (n+1)^2 ∧ 1 ≤ ν (m : ℂ) := by
  by_cases hn : n = 0
  · subst n
    exact ⟨1, by simp⟩
  have := ultrametric ((n+1+1 : ℕ) : ℂ) (-((n+1 : ℕ) : ℂ))
  rw [Nat.cast_add, Nat.cast_one, add_right_comm, add_neg_cancel, zero_add,
    map_one, AbsoluteValue.map_neg, ← Nat.cast_one (R := ℂ), ← Nat.cast_add, le_max_iff] at this
  rcases this with h|h
  · exact ⟨_, by omega, by nlinarith only [Nat.pos_of_ne_zero hn], h⟩
  · exact ⟨_, by omega, by nlinarith, h⟩

omit [UltrametricAbsoluteValue ℂ] in
open Polynomial in
private lemma average {m n : ℕ} (hn : n < m) [NeZero m] [Fintype (rootsOfUnity m ℂ)]
    {f : ℂ → A → ℂ} (hf : ∀ i, ∃ a b, ∀ z, f z i = a + z*b) :
    (m : ℂ) • tpow (f 0) n = ∑ z : rootsOfUnity m ℂ, tpow (f z.val) n := by
  choose a b eq using hf
  ext w
  let g i := C (a i) + X * C (b i)
  let p := ∏ i, g (w i)
  have deg : p.natDegree < m := by
    refine lt_of_le_of_lt ((natDegree_prod_le ..).trans ?_) hn
    have one (i : Fin n) (_ : i ∈ Finset.univ) : (g (w i)).natDegree ≤ 1 := by
      unfold g; compute_degree!
    simpa using Finset.sum_le_sum one
  have e (z : ℂ) : p.eval z = tpow (f z) n w := by
    simp only [p, g, eval_prod, tpow_apply, eq, eval_add, eval_mul, eval_X, eval_C]
  have card := (Complex.isPrimitiveRoot_exp m NeZero.out).card_rootsOfUnity
  rw [Nat.card_eq_fintype_card] at card
  simpa only [pow_zero, inv_one, one_smul, Algebra.algebraMap_self, RingHom.id_apply,
    coeff_zero_eq_eval_zero, e, card, Pi.smul_apply, Finset.sum_apply] using
    (sum_roots_extract deg (NeZero.pos m)).symm

/-- Disk rule at p for a line. -/
public theorem disk [Finite A] [Nonempty A] {t : ℝ} (P : NonarchimedeanPrice ℂ t)
    (L : Layout Plane A) {f : ℂ → A → ℂ}
    (hf : ∀ i, ∃ a b, ∀ z, f z i = a + z*b)
    {c : ℝ} (h : ∀ z, ν z = 1 → P.ρ L (f z) ≤ c) :
    P.ρ L (f 0) ≤ c := by
  classical
  have hc : 0 ≤ c := (P.nonneg ..).trans (h 1 (map_one _))
  let s := insert 0 L.finite_supp.toFinset
  have hw := PeriodRelations.TensorCost.width_nonneg s
  refine Profile.le_of_slow Bool hc hw fun n => ?_
  obtain ⟨m,hn,hm,ha⟩ := grid n
  have : NeZero m := ⟨by omega⟩
  let := Fintype.ofFinite (rootsOfUnity m ℂ)
  rw [← P.pow, mul_comm (width s), Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    rpow_bits, mul_comm]
  refine (le_mul_of_one_le_left (P.nonneg ..) (Real.one_le_rpow ha P.tpos.le)).trans ?_
  rw [← P.smul, average hn hf]
  refine (P.sum_le (s := s) (by simp [s]) ((L.supp_pow n).trans (by simp [s]))
    (b := c ^ n) ?_).trans ?_
  · intro z
    rw [P.pow]
    apply pow_le_pow_left₀ (P.nonneg ..)
    apply h
    rw [← pow_left_inj₀ (ν.nonneg _) zero_le_one (NeZero.ne m), ← map_pow,
      ← Units.val_pow_eq_pow_val, show z.val ^ m = 1 from z.property]
    simp
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr ?_) hw
    rw [← Nat.card_eq_fintype_card, (Complex.isPrimitiveRoot_exp m NeZero.out).card_rootsOfUnity]
    simpa using hm

end OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice
