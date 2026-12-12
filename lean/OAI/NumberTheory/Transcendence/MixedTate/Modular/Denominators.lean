module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SimplicityInputs
import Mathlib.Algebra.Polynomial.Identities
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

/-!
# Finiteness of denominators

For our rigidity argument: rational-coefficient `Q`, related by
a polynomial equation between `S` and `S(Q)` (`S` integral with
linear coefficient one). We give a direct Eisenstein argument.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Denominators

open PowerSeries Filter
local notation "cf" => PowerSeries.coeff

variable {R : Subring ℂ} {x y z : PowerSeries ℂ}

def series (R : Subring ℂ) : Subring (PowerSeries ℂ) where
  carrier := {x | ∀ n, cf n x ∈ R}
  zero_mem' n := by simp
  one_mem' n := by rw [coeff_one]; split <;> simp
  add_mem' hx hy n := by rw [map_add]; exact R.add_mem (hx _) (hy _)
  neg_mem' hx n := by rw [map_neg]; exact R.neg_mem (hx _)
  mul_mem' hx hy n := by
    rw [coeff_mul]; exact sum_mem fun _ _ => R.mul_mem (hx _) (hy _)

theorem mem_series : x ∈ series R ↔ ∀ n, cf n x ∈ R := .rfl

theorem c_mem {c : ℂ} (hc : c ∈ R) : C c ∈ series R := by
  intro n; rw [coeff_C]; split <;> simp [hc]

private theorem cf_subst (h : y.constantCoeff = 0) (n : ℕ) :
    cf n (subst y x) = ∑ i ∈ Finset.range (n+2), cf i x * cf n (y^i) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero h)]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  by_contra! he
  simp at he
  apply hi
  dsimp only
  rw [X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr h) i) n (by omega), smul_zero]

theorem subst_mem (hx : x ∈ series R) (hy : y ∈ series R) (h0 : y.constantCoeff = 0) :
    subst y x ∈ series R := by
  intro n
  rw [cf_subst h0]
  exact sum_mem fun i _ => R.mul_mem (hx i) (mem_series.mp ((series R).pow_mem hy i) n)

theorem subst_diff (hy : y.constantCoeff = 0) (hz : z.constantCoeff = 0)
    {n : ℕ} (h : ∀ i < n, cf i y = cf i z) (hx : cf 1 x = 1) :
    cf n (subst y x) - cf n (subst z x) = cf n y - cf n z := by
  have d : X^n ∣ y - z := X_pow_dvd_iff.mpr fun i hi => by rw [map_sub, h i hi, sub_self]
  rw [cf_subst hy, cf_subst hz, ← Finset.sum_sub_distrib, Finset.sum_eq_single 1]
  · simp [hx]
  · rintro (_|i) _ hi
    · simp
    rw [← mul_sub, ← map_sub, (X_pow_dvd_iff (n := n+1)).mp _ n n.lt_succ_self, mul_zero]
    rw [pow_succ, pow_succ, pow_succ,
      show y^i * y - z^i * z = (y^i-z^i)*y + (y-z)*z^i by ring]
    exact dvd_add (mul_dvd_mul (d.trans (sub_dvd_pow_sub_pow ..)) (X_dvd_iff.mpr hy))
      (mul_dvd_mul d (dvd_pow (X_dvd_iff.mpr hz) (by omega)))
  · simp

private noncomputable def head (y : PowerSeries ℂ) (n : ℕ) : PowerSeries ℂ :=
  mk fun i => if i < n then cf i y else 0

private theorem cf_head (i n : ℕ) : cf i (head y n) = if i < n then cf i y else 0 :=
  coeff_mk ..

private theorem head_mem {n : ℕ} (h : ∀ i < n, cf i y ∈ R) : head y n ∈ series R := by
  intro i; rw [cf_head]; split
  · exact h i ‹_›
  · exact R.zero_mem

theorem of_subst_mem (hx : x ∈ series R) (hx1 : cf 1 x = 1)
    (h0 : y.constantCoeff = 0) (h : subst y x ∈ series R) : y ∈ series R := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have c0 : (head y n).constantCoeff = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, cf_head, coeff_zero_eq_constantCoeff_apply, h0,
        ite_self]
    have e := subst_diff h0 c0 (n := n) (fun i hi => by rw [cf_head, ite_eq_left hi]) hx1
    rw [cf_head, ite_eq_right (lt_irrefl n), sub_zero] at e
    rw [← e]
    exact R.sub_mem (h n) (subst_mem hx (head_mem ih) c0 n)

def localize (n : ℕ) : Subring ℂ :=
  Subring.closure {((n.factorial : ℕ) : ℂ)⁻¹}

def rationals : Subring ℂ := (algebraMap ℚ ℂ).range

theorem eventually_localize {c : ℂ} (hc : c ∈ rationals) : ∀ᶠ n in atTop, c ∈ localize n := by
  obtain ⟨q, rfl⟩ := hc
  filter_upwards [eventually_ge_atTop q.den] with n hn
  obtain ⟨k,hk⟩ := Nat.dvd_factorial q.den_pos hn
  rw [eq_ratCast, Rat.cast_def, show (q.num : ℂ) / q.den = q.num * k * (n.factorial : ℂ)⁻¹ by
    rw [← div_eq_mul_inv, div_eq_div_iff (Nat.cast_ne_zero.mpr q.den_pos.ne')
      (Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'), hk, Nat.cast_mul]
    ring]
  exact mul_mem (mul_mem (intCast_mem _ _) (natCast_mem _ _)) (Subring.subset_closure rfl)

theorem localize_le (n) : localize n ≤ rationals := by
  refine Subring.closure_le.mpr (Set.singleton_subset_iff.mpr ⟨(n.factorial : ℚ)⁻¹, ?_⟩)
  rw [map_inv₀, map_natCast]

theorem series_mono {S : Subring ℂ} (h : R ≤ S) : series R ≤ series S :=
  fun _ hx n => h (hx n)

private theorem cf_first {m n : ℕ} (hx : ∀ i < m, cf i x = 0) (hy : ∀ i < n, cf i y = 0) :
    cf (m+n) (x * y) = cf m x * cf n y := by
  rw [coeff_mul, Finset.sum_eq_single_of_mem (m,n) (by simp)]
  rintro ⟨i,j⟩ hne h
  simp only [Finset.mem_antidiagonal] at hne
  dsimp
  obtain h' | h' : i < m ∨ j < n := by simp only [ne_eq, Prod.mk.injEq] at h; omega
  · rw [hx i h', zero_mul]
  · rw [hy j h', mul_zero]

variable {P : Polynomial (PowerSeries ℂ)}

private theorem eval_mem (hP : ∀ i, P.coeff i ∈ series R) (hy : y ∈ series R) :
    P.eval y ∈ series R := by
  rw [Polynomial.eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hP i) (pow_mem hy i)

private theorem der_mem (hP : ∀ i, P.coeff i ∈ series R) (i) :
    P.derivative.coeff i ∈ series R := by
  rw [Polynomial.coeff_derivative]
  exact mul_mem (hP _) (add_mem (natCast_mem _ _) (one_mem _))

private theorem step (h : P.eval y = 0) (hP : ∀ i, P.coeff i ∈ series R)
    {m n : ℕ} (hm : ∀ i < m, cf i (P.derivative.eval y) = 0)
    (hne : cf m (P.derivative.eval y) ≠ 0) (hinv : (cf m (P.derivative.eval y))⁻¹ ∈ R)
    (hn : m < n) (hrec : ∀ i < n, cf i y ∈ R) : cf n y ∈ R := by
  have hlow (i : ℕ) (hi : i < n) : cf i (head y n - y) = 0 := by
    rw [map_sub, cf_head, ite_eq_left hi, sub_self]
  obtain ⟨k, hk⟩ := P.binomExpansion y (head y n - y)
  rw [add_sub_cancel, h, zero_add] at hk
  have hi := eval_mem hP (head_mem hrec) (m+n)
  have hd : X ^ (n*2) ∣ k * (head y n - y)^2 := by
    rw [pow_mul]
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_pow_dvd_iff.mpr hlow) 2) _
  rw [hk, map_add, X_pow_dvd_iff.mp hd _ (by omega), add_zero, cf_first hm hlow, map_sub,
    cf_head, ite_eq_right (lt_irrefl n), zero_sub] at hi
  have hi' := R.mul_mem hinv hi
  rwa [inv_mul_cancel_left₀ hne, neg_mem_iff] at hi'

theorem eisenstein (hy : y ∈ series rationals) (hP0 : P ≠ 0) (h : P.eval y = 0)
    (hP : ∀ᶠ s in atTop, ∀ i, P.coeff i ∈ series (localize s)) :
    ∀ᶠ s in atTop, y ∈ series (localize s) := by
  classical
  induction d : P.natDegree using Nat.strong_induction_on generalizing P with
  | h d ih =>
    have hd : P.natDegree ≠ 0 := by
      intro he
      rw [Polynomial.eq_C_of_natDegree_eq_zero he, Polynomial.eval_C] at h
      exact hP0 (by rw [Polynomial.eq_C_of_natDegree_eq_zero he, h, map_zero])
    by_cases he : P.derivative.eval y = 0
    · have : CharZero (PowerSeries ℂ) := constantCoeff.charZero
      exact ih _ (d ▸ Polynomial.natDegree_derivative_lt hd)
        (Polynomial.derivative_ne_zero.mpr hd) he (hP.mono fun _ => der_mem) rfl
    obtain ⟨m, hm, hm'⟩ : ∃ m, cf m (P.derivative.eval y) ≠ 0 ∧
        ∀ i < m, cf i (P.derivative.eval y) = 0 := by
      have hh : ∃ m, cf m (P.derivative.eval y) ≠ 0 := by
        by_contra! hz; exact he (by ext m; rw [hz, map_zero])
      exact ⟨_, Nat.find_spec hh, fun i hi => not_not.mp (Nat.find_min hh hi)⟩
    have hinv : (cf m (P.derivative.eval y))⁻¹ ∈ rationals := by
      obtain ⟨s, hs⟩ := hP.exists
      obtain ⟨q,hq⟩ := eval_mem (der_mem (fun i => series_mono (localize_le s) (hs i))) hy m
      exact ⟨q⁻¹, by rw [map_inv₀, hq]⟩
    have hinit : ∀ᶠ s in atTop, ∀ i ≤ m, cf i y ∈ localize s :=
      (eventually_all_finite (Set.finite_Iic m)).mpr fun i _ => eventually_localize (hy i)
    filter_upwards [hP, eventually_localize hinv, hinit] with s hPs hinv hinit n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      obtain hn|hn := le_or_gt n m
      · exact hinit n hn
      · exact step h hPs hm' hm hinv hn ih

private theorem indep (h0 : x.constantCoeff = 0) (hx : x ≠ 0) {n : ℕ} (a : Fin n → ℂ)
    (h : ∑ i, C (a i) * x^i.val = 0) (i) : a i = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    simp only [Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ,
      ← mul_assoc, ← Finset.sum_mul] at h
    have h₀ : a 0 = 0 := by simpa [h0] using congrArg constantCoeff h
    rw [h₀, map_zero, zero_add, mul_eq_zero, or_iff_left hx] at h
    exact Fin.cases h₀ (ih _ h) i

variable {n : ℕ} {a : Fin n → Fin n → ℂ}

private theorem descend (hx : x ∈ series rationals) (hy : y ∈ series rationals)
    (hr : ∑ i, ∑ j, C (a i j) * x^i.val * y^j.val = 0) (l : ℂ →ₗ[ℚ] ℂ) :
    ∑ i, ∑ j, C (l (a i j)) * x^i.val * y^j.val = 0 := by
  have lin (c d : ℂ) (hd : d ∈ rationals) : l (c*d) = l c * d := by
    obtain ⟨r,rfl⟩ := hd
    rw [mul_comm, mul_comm (l _), ← Algebra.smul_def, map_smul, Algebra.smul_def]
  ext k
  have hk := congrArg l (congrArg (cf k) hr)
  simp only [mul_assoc, map_sum, coeff_C_mul, map_zero] at hk ⊢
  rw [← hk]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact (lin _ _ ((series rationals).mul_mem (pow_mem hx _) (pow_mem hy _) k)).symm

private theorem relation (h0 : x.constantCoeff = 0) (hne : x ≠ 0)
    (hx : ∀ᶠ s in atTop, x ∈ series (localize s)) (hy : y ∈ series rationals)
    (ha : a ≠ 0) (hr : ∑ i, ∑ j, C (a i j) * x^i.val * y^j.val = 0) :
    ∀ᶠ s in atTop, y ∈ series (localize s) := by
  obtain ⟨i,j,hij⟩ : ∃ i j, a i j ≠ 0 := by by_contra! h; exact ha (by ext; apply h)
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℚ hij
  let l : ℂ →ₗ[ℚ] ℂ := (Algebra.linearMap ℚ ℂ).comp f
  have h1 : l (a i j) = 1 := by change algebraMap ℚ ℂ _ = _; rw [hf, map_one]
  have hl : ∀ᶠ s in atTop, ∀ i j, l (a i j) ∈ localize s :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_localize ⟨_,rfl⟩
  let P := ∑ j : Fin n, Polynomial.monomial j.val (∑ i, C (l (a i j)) * x^i.val)
  refine eisenstein (P := P) hy ?_ ?_ ?_
  · intro hP
    have hc := congrArg (fun p : Polynomial (PowerSeries ℂ) => p.coeff j.val) hP
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero,
      Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hc
    exact one_ne_zero (h1.symm.trans (indep h0 hne (fun i => l (a i j)) hc i))
  · simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.sum_mul]
    obtain ⟨s,hs⟩ := hx.exists
    rw [Finset.sum_comm]
    exact descend (series_mono (localize_le s) hs) hy hr l
  · filter_upwards [hx, hl] with s xs ls k
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    refine sum_mem fun j _ => ?_
    split
    · exact sum_mem fun i _ => mul_mem (c_mem (ls _ _)) (pow_mem xs _)
    · exact zero_mem _

theorem of_relation (h0 : x.constantCoeff = 0) (h1 : cf 1 x = 1)
    (hx : ∀ᶠ s in atTop, x ∈ series (localize s))
    (hy : y ∈ series rationals) (hy0 : y.constantCoeff = 0)
    (ha : a ≠ 0) (hr : ∑ i, ∑ j, C (a i j) * x^i.val * subst y x^j.val = 0) :
    HasFinitePrimes y := by
  obtain ⟨s,hs⟩ := hx.exists
  have hn : x ≠ 0 := fun he => one_ne_zero (by rwa [he, map_zero, eq_comm] at h1)
  obtain ⟨t,ht,ht'⟩ := (hx.and (relation h0 hn hx
    (subst_mem (series_mono (localize_le s) hs) hy hy0) ha hr)).exists
  exact ⟨_, Nat.factorial_pos t, of_subst_mem ht h1 hy0 ht'⟩

theorem of_mul_mem (hx0 : x.constantCoeff = 1)
    (hx : x ∈ series R) (hxy : x*y ∈ series R) : y ∈ series R := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hlow (i : ℕ) (hi : i < n) : cf i (y - head y n) = 0 := by
      rw [map_sub, cf_head, ite_eq_left hi, sub_self]
    have he : x * (y - head y n) ∈ series R := by
      rw [mul_sub]; exact sub_mem hxy (mul_mem hx (head_mem ih))
    specialize he (0+n)
    rwa [cf_first (fun _ hi => (Nat.not_lt_zero _ hi).elim) hlow,
      coeff_zero_eq_constantCoeff_apply, hx0, one_mul, map_sub, cf_head, ite_eq_right (lt_irrefl n),
      sub_zero] at he

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Denominators
