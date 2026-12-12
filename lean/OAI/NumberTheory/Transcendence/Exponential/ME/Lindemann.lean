module

import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic
import Mathlib.Algebra.Order.Monoid.Prod

public import OAI.NumberTheory.Transcendence.Exponential.ME.Source
public import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import all Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart

/-! # Hermite argument and Lindemann–Weierstrass

An integral exponential linear form and all its conjugate linear forms
cannot simultaneously be too small.

Use Hermite–Padé approximants to exp obtained from polynomials vanishing
to high order at the exponent nodes. Allowing the polynomial extra degree
less than the number of nodes gives a simple rank property. This avoids
any need for primes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.ME

theorem HeightInput.assemblyStep : HeightInput := by
  refine ⟨Arith.height_nonneg, fun a d hd b hb => ?_⟩
  have hn := Arith.height_nonneg a
  have hb0 := hn.trans hb
  have le : Real.exp ((minpoly ℚ a).natDegree * Arith.height a) ≤
      Real.exp ((d + 1 : ℝ) * b) := by
    gcongr
    exact (Nat.cast_le.mpr hd).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨m,h,hle,hi⟩ := Arith.exists_nat_denom_single a
  exact ⟨hd, Real.one_le_exp_iff.mpr (by positivity), fun σ =>
      (Arith.norm_map_le (qbar.val.toRingHom.comp σ.toAlgHom.toRingHom) a).trans le,
    m, h, hle.trans le, hi⟩

end OAI.NumberTheory.Transcendence.Exponential.ME

namespace OAI.NumberTheory.Transcendence.Exponential.ME.LW

open Polynomial Finset Module
open scoped Nat

variable (S : Finset qbar) (D L : ℕ)

def basePoly : qbar[X] := ∏ a ∈ S, (C (D:qbar) * (X - C a)) ^ L

def auxPoly (r : ℕ) : qbar[X] := basePoly S D L * (C (D:qbar) * X) ^ r

variable {S D L}

lemma basePoly_ne (hd : 0 < D) : basePoly S D L ≠ 0 :=
  prod_ne_zero_iff.mpr fun a _ => pow_ne_zero _ (mul_ne_zero
    (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hd.ne')) (X_sub_C_ne_zero a))

lemma basePoly_degree : (basePoly S D L).natDegree ≤ S.card * L := by
  unfold basePoly
  apply (natDegree_prod_le _ _).trans
  apply le_trans _ (show ∑ _a ∈ S, L ≤ S.card * L from by simp)
  refine sum_le_sum fun a _ => ?_
  rw [natDegree_pow]
  refine (Nat.mul_le_mul_left L (natDegree_C_mul_le _ _)).trans ?_
  rw [natDegree_X_sub_C, mul_one]

lemma basePoly_dvd {a : qbar} (ha : a ∈ S) :
    (X - C a)^L ∣ basePoly S D L := by
  unfold basePoly
  apply dvd_trans _ (dvd_prod_of_mem _ ha)
  rw [mul_pow]
  exact dvd_mul_left _ _

lemma rank_bound {P : qbar[X]} (hp : P ≠ 0)
    (hm : ∀ a ∈ S, (X - C a)^L ∣ P)
    (hz : ∀ a ∈ S, (sumIDeriv P).eval a = 0) :
    S.card * (L+1) ≤ P.natDegree := by
  classical
  let U := sumIDeriv P
  have e : derivative U = U - P := by
    exact eq_sub_of_add_eq' (sumIDeriv_eq_self_add P).symm
  have hu : U ≠ 0 := by
    intro h
    rw [h, map_zero, zero_sub] at e
    exact hp (neg_eq_zero.mp e.symm)
  calc
    _ = ∑ _a ∈ S, (L+1) := by simp
    _ ≤ ∑ a ∈ S, U.roots.count a := by
      refine sum_le_sum fun a ha => ?_
      rw [count_roots]
      apply lt_rootMultiplicity_of_isRoot_iterate_derivative hu
      intro n hn
      induction n with
      | zero => exact hz a ha
      | succ n ih =>
        rw [Function.iterate_succ_apply, e, iterate_derivative_sub, IsRoot, eval_sub]
        exact sub_eq_zero.mpr ((ih (Nat.le_of_succ_le hn)).trans
          (isRoot_iterate_derivative_of_lt_rootMultiplicity
            (Nat.lt_of_lt_of_le hn ((le_rootMultiplicity_iff hp).mpr (hm a ha)))).symm)
    _ ≤ U.roots.card := by
      rw [← Multiset.toFinset_sum_count_eq]
      apply sum_le_sum_of_subset
      intro a ha
      exact Multiset.mem_toFinset.mpr ((mem_roots hu).mpr (hz a ha))
    _ ≤ U.natDegree := card_roots' _
    _ ≤ _ := by
      unfold U
      rw [sumIDeriv_apply]
      exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_iterate_derivative _ _).trans (Nat.sub_le _ _)

lemma reach (hd : 0 < D) (v : S → qbar) (L : ℕ) :
    ∃ Q : degreeLT qbar S.card,
      ∀ a : S, (sumIDeriv (basePoly S D L * Q.val)).eval a.val = v a := by
  let f : (degreeLT qbar S.card) →ₗ[qbar] S → qbar :=
    { toFun := fun Q a => (sumIDeriv (basePoly S D L * Q.val)).eval a.val
      map_add' := fun _ _ => by ext; simp [mul_add]
      map_smul' := fun _ _ => by ext; simp }
  suffices Function.Surjective f by
    obtain ⟨Q,h⟩ := this v
    exact ⟨Q, congrFun h⟩
  let e := degreeLTEquiv qbar S.card
  let : FiniteDimensional qbar (degreeLT qbar S.card) :=
    FiniteDimensional.of_injective e.toLinearMap (fun x y h => e.injective h)
  have hdim : finrank qbar (degreeLT qbar S.card) = finrank qbar (S → qbar) := by
    rw [e.finrank_eq, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card,
      Fintype.card_fin, Fintype.card_coe]
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro Q hQ
    apply Subtype.ext
    change Q.val = 0
    by_contra ne
    have a := rank_bound (mul_ne_zero (basePoly_ne hd (L := L)) ne)
      (fun a ha => dvd_mul_of_dvd_left (basePoly_dvd ha) _)
      (S := S) (L := L) (fun a ha => congrFun hQ ⟨a,ha⟩)
    have deg : Q.val.natDegree < S.card := by
      have := mem_degreeLT.mp Q.2
      rwa [degree_eq_natDegree ne, Nat.cast_lt] at this
    rw [mul_add, mul_one] at a
    exact (add_lt_add_of_le_of_lt basePoly_degree deg).not_ge (a.trans natDegree_mul_le)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (K := qbar) (V := degreeLT qbar S.card) (V₂ := S → qbar) hdim (f := f)).mp hinj

variable {J : Type} [Fintype J]

lemma nonvanish {μ t : J → qbar} (hs : ∀ j, μ j ∈ S)
    (uniq : ∃ j, t j ≠ 0 ∧ ∀ k, t k ≠ 0 → μ k = μ j → k = j)
    (hd : 0 < D) (L : ℕ) :
    ∃ r < S.card, ∑ j, t j * (sumIDeriv (auxPoly S D L r)).eval (μ j) ≠ 0 := by
  classical
  by_contra! hall
  obtain ⟨j,hj,uniq⟩ := uniq
  obtain ⟨Q,hQ⟩ := reach hd (fun a : S => if a.val = μ j then 1 else 0) L
  have ne : ∑ k, t k * (sumIDeriv (basePoly S D L * Q.val)).eval (μ k) ≠ 0 := by
    rw [sum_eq_single j]
    · rw [hQ ⟨_, hs j⟩]
      simpa
    · intro k _ hk
      rw [hQ ⟨_, hs k⟩]
      by_cases h : t k = 0
      · rw [h, zero_mul]
      · rw [ite_eq_right (mt (uniq k h) hk), mul_zero]
    · simp
  apply ne
  by_cases qz : Q.val = 0
  · simp [qz]
  have deg := mem_degreeLT.mp Q.2
  rw [degree_eq_natDegree qz, Nat.cast_lt] at deg
  rw [Q.val.as_sum_range_C_mul_X_pow' deg, Finset.mul_sum, map_sum]
  simp_rw [eval_finsetSum, Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro r hr
  let c := Q.val.coeff r / D^r
  have e : basePoly S D L * (C (Q.val.coeff r) * X^r) = c • auxPoly S D L r := by
    rw [auxPoly, ← mul_smul_comm, smul_eq_C_mul, mul_pow,
      ← mul_assoc (C c), ← map_pow, ← map_mul, div_mul_cancel₀]
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hd.ne')
  rw [e, map_smul]
  simp_rw [eval_smul, smul_eq_mul, mul_left_comm (t _) c]
  rw [← Finset.mul_sum, hall r (mem_range.mp hr), mul_zero]

lemma integral_coeff (h : ∀ a ∈ S, IsIntegral ℤ ((D:qbar) * a))
    {a : qbar} (ha : a ∈ S) (L r n : ℕ) :
    IsIntegral ℤ ((taylor a (auxPoly S D L r)).coeff n) := by
  let f := (integralClosure ℤ qbar).val.toRingHom
  suffices taylorAlgHom a (auxPoly S D L r) ∈ lifts f by
    obtain ⟨x,hx⟩ := (lifts_iff_coeff_lifts _).mp this n
    change x.val = (taylor a _).coeff n at hx
    rw [← hx]
    exact x.property
  have int {x : qbar} (hx : IsIntegral ℤ x) : C x ∈ lifts f :=
    C'_mem_lifts ⟨⟨x,hx⟩,rfl⟩
  have intx : C (D:qbar) * X ∈ lifts f :=
    mul_mem (int (isIntegral_natCast D)) (X_mem_lifts f)
  rw [auxPoly, basePoly, map_mul, map_pow, map_prod]
  apply mul_mem
  · refine prod_mem fun b hb => ?_
    rw [map_pow]
    apply pow_mem
    change taylor a _ ∈ _
    rw [taylor_mul, taylor_C, map_sub, taylor_X, taylor_C, add_sub_assoc,
      mul_add, mul_sub, ← map_mul, ← map_mul, ← map_sub]
    exact add_mem intx (int ((h _ ha).sub (h _ hb)))
  · apply pow_mem
    change taylor a _ ∈ _
    rw [taylor_mul, taylor_C, taylor_X, mul_add, ← map_mul]
    exact add_mem intx (int (h _ ha))

lemma integral_entry (h : ∀ a ∈ S, IsIntegral ℤ ((D:qbar) * a))
    {a : qbar} (ha : a ∈ S) (L r : ℕ) :
    IsIntegral ℤ ((sumIDeriv (auxPoly S D L r)).eval a / L !) := by
  by_cases hz : auxPoly S D L r = 0
  · rw [hz, map_zero, eval_zero, zero_div]
    exact isIntegral_zero
  rw [sumIDeriv_apply, eval_finsetSum, Finset.sum_div]
  apply IsIntegral.sum
  intro n _
  rcases lt_or_ge n L with hn|hn
  · have hmul : L ≤ rootMultiplicity a (auxPoly S D L r) :=
      (le_rootMultiplicity_iff hz).mpr (dvd_mul_of_dvd_left (basePoly_dvd ha) _)
    have := isRoot_iterate_derivative_of_lt_rootMultiplicity (hn.trans_le hmul)
    unfold IsRoot at this
    rw [this, zero_div]
    exact isIntegral_zero
  · obtain ⟨m,hm⟩ := Nat.factorial_dvd_factorial hn
    rw [← factorial_smul_hasseDeriv, LinearMap.smul_apply, eval_smul, ← taylor_coeff,
      nsmul_eq_mul, hm, Nat.cast_mul, mul_assoc, mul_div_cancel_left₀ _
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L))]
    exact (isIntegral_natCast _).mul (integral_coeff h ha L r n)

lemma norm_at_zero {P : ℂ[X]} {R H : ℝ} (hr : 1 ≤ R)
    (hp : ∀ z : ℂ, ‖z‖ ≤ R → ‖P.eval z‖ ≤ H)
    {M : ℕ} (hM : P.natDegree < M) :
    ‖(sumIDeriv P).eval 0‖ ≤ M * ((M:ℝ)^M * H) := by
  rw [sumIDeriv_apply_of_lt hM, eval_finsetSum]
  apply le_trans (norm_sum_le_of_le _ (n := fun _ => (M:ℝ)^M * H) _) (by simp)
  intro n hn
  have e (k : ℕ) : iteratedDeriv k (fun z => P.eval z) =
      fun z => (derivative^[k] P).eval z := by
    induction k with
    | zero => rw [iteratedDeriv_zero, Function.iterate_zero_apply]
    | succ k ih =>
      rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
      funext z
      exact (Polynomial.hasDerivAt _ _).deriv
  rw [← congrFun (e n)]
  apply (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n one_pos
    (f := fun z => P.eval z) P.differentiable.diffContOnCl
    (fun z hz => hp z ((show ‖z‖ = 1 from by simpa using hz).le.trans hr))).trans
  rw [one_pow, div_one]
  exact mul_le_mul_of_nonneg_right (by
    exact_mod_cast (Nat.factorial_le (mem_range.mp hn).le).trans (Nat.factorial_le_pow M))
    ((norm_nonneg _).trans (hp 0 (by rw [norm_zero]; exact zero_le_one.trans hr)))

lemma err_at {P : ℂ[X]} {R H : ℝ}
    (hp : ∀ z : ℂ, ‖z‖ ≤ R → ‖P.eval z‖ ≤ H)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(sumIDeriv P).eval z - Complex.exp z * (sumIDeriv P).eval 0‖ ≤
      Real.exp R * R * (Real.exp R * H) := by
  have e : Complex.exp z * (sumIDeriv P).eval 0 - (sumIDeriv P).eval z =
      Complex.exp z * z *
        ∫ x in 0..1, Complex.exp (-(x • z)) * P.eval (x • z) := by
    rw [mul_assoc, _root_.LindemannWeierstrass.integral_exp_mul_eval,
      mul_add, mul_neg, ← mul_assoc, ← Complex.exp_add]
    simp [sub_eq_add_neg, add_comm]
  rw [norm_sub_rev, e, norm_mul, norm_mul, Complex.norm_exp]
  have : 0 ≤ R := (norm_nonneg _).trans hz
  gcongr
  · exact (Complex.re_le_norm _).trans hz
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp R * H) _) (by simp)
  intro x hx
  rw [Set.uIoc_of_le zero_le_one] at hx
  have h : ‖x • z‖ ≤ R := by
    rw [norm_smul, Real.norm_of_nonneg hx.1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx.2).trans hz
  rw [norm_mul, Complex.norm_exp]
  gcongr
  · exact (Complex.re_le_norm _).trans (by rwa [norm_neg])
  · exact hp _ h

/-- Combined size bound for the weighted sum of approximants. -/
def cost (j M : ℕ) (H R T tiny : ℝ) : ℝ :=
  tiny * (M * ((M:ℝ)^M * H)) +
    j * (T * (Real.exp R * R * (Real.exp R * H)))

lemma weighted {P : ℂ[X]} {R H T tiny : ℝ} (hr : 1 ≤ R)
    (hp : ∀ z : ℂ, ‖z‖ ≤ R → ‖P.eval z‖ ≤ H)
    {M : ℕ} (hM : P.natDegree < M) {z t : J → ℂ}
    (hz : ∀ j, ‖z j‖ ≤ R) (ht : ∀ j, ‖t j‖ ≤ T)
    (bad : ‖∑ j, t j * Complex.exp (z j)‖ ≤ tiny) :
    ‖∑ j, t j * (sumIDeriv P).eval (z j)‖ ≤ cost (Fintype.card J) M H R T tiny := by
  apply le_trans (norm_le_insert' _ ((∑ j, t j * Complex.exp (z j)) * (sumIDeriv P).eval 0))
  apply add_le_add
  · rw [norm_mul]
    exact mul_le_mul bad (norm_at_zero hr hp hM) (norm_nonneg _) ((norm_nonneg _).trans bad)
  · rw [Finset.sum_mul, ← sum_sub_distrib, ← card_univ, ← nsmul_eq_mul, ← sum_const]
    refine norm_sum_le_of_le _ fun j _ => ?_
    rw [mul_assoc, ← mul_sub, norm_mul]
    exact mul_le_mul (ht j) (err_at hp (hz j)) (norm_nonneg _) ((norm_nonneg _).trans (ht j))

lemma auxPoly_norm {R : ℝ} (hr : 1 ≤ R) (hd : 0 < D)
    (f : qbar →+* ℂ) (h : ∀ a ∈ S, ‖f a‖ ≤ R)
    {r M : ℕ} (hm : S.card * L + r ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ R) :
    ‖((auxPoly S D L r).map f).eval z‖ ≤ (D * (2*R)) ^ M := by
  apply le_trans _ (pow_le_pow_right₀ (by
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd)
      (by linarith)) hm)
  rw [pow_add, mul_comm S.card, pow_mul, ← prod_const]
  unfold auxPoly basePoly
  simp only [Polynomial.map_mul, Polynomial.map_prod, Polynomial.map_pow, map_C,
    Polynomial.map_sub, map_X, eval_mul, eval_prod, eval_pow, eval_C, eval_sub, eval_X,
    norm_mul, norm_prod, norm_pow]
  simp only [map_natCast, Complex.norm_natCast]
  gcongr with a ha
  · exact (norm_sub_le _ _).trans (by linarith [h a ha])
  · linarith

lemma auxPoly_degree (r : ℕ) :
    (auxPoly S D L r).natDegree ≤ S.card * L + r := by
  apply natDegree_mul_le.trans
  apply add_le_add basePoly_degree
  rw [natDegree_pow]
  refine (Nat.mul_le_mul_left r (natDegree_C_mul_le _ _)).trans ?_
  rw [natDegree_X, mul_one]

def Small (j D L : ℕ) (R T tiny : ℝ) : Prop :=
  let M := (j+1)*(L+1)
  cost j M ((D * (2*R))^M) R T tiny < L !

/-- All-conjugates lower bound. -/
lemma absurd_small {R T tiny : ℝ} (hr : 1 ≤ R) (hd : 0 < D)
    (small : Small (Fintype.card J) D L R T tiny)
    (μ t : J → qbar)
    (uniq : ∃ j, t j ≠ 0 ∧ ∀ k, t k ≠ 0 → μ k = μ j → k = j)
    (intμ : ∀ j, IsIntegral ℤ ((D:qbar) * μ j))
    (intt : ∀ j, IsIntegral ℤ (t j))
    (refμ : ∀ σ : GQ, ∀ j, ‖σ (μ j)‖ ≤ R)
    (reft : ∀ σ : GQ, ∀ j, ‖σ (t j)‖ ≤ T)
    (bad : ∀ σ : GQ, ‖∑ j, (σ (t j) : ℂ) * Complex.exp (σ (μ j))‖ ≤ tiny) :
    False := by
  classical
  let S := univ.image μ
  have mem j : μ j ∈ S := mem_image_of_mem _ (mem_univ j)
  have hs : S.card ≤ Fintype.card J := card_image_le.trans card_univ.le
  obtain ⟨r,hrr,ne⟩ := nonvanish mem uniq hd L
  apply div_ne_zero ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero L))
  apply Shared.zero_of_conjugates_small
  · rw [Finset.sum_div]
    apply IsIntegral.sum
    intro j _
    rw [mul_div_assoc]
    apply (intt j).mul
    refine integral_entry ?_ (mem j) _ _
    simpa [S] using intμ
  intro σ
  let f := qbar.val.toRingHom.comp σ.toAlgHom.toRingHom
  have hm : S.card * L + r < (Fintype.card J + 1) * (L+1) := by
    rw [mul_add, mul_one]
    exact add_lt_add_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ_of_le hs))
      (hrr.trans_le (Nat.le_succ_of_le hs))
  change ‖f _‖ < 1
  rw [map_div₀, map_natCast, norm_div, Complex.norm_natCast, div_lt_one
    (Nat.cast_pos.mpr (Nat.factorial_pos L)), map_sum]
  simp_rw [map_mul, ← eval_map_apply, ← sumIDeriv_map]
  refine lt_of_le_of_lt (weighted hr (auxPoly_norm hr hd f ?_ hm.le)
    (lt_of_le_of_lt (natDegree_map_le.trans (auxPoly_degree r)) hm)
    (refμ σ) (reft σ) (bad σ)) small
  intro a ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp ha
  exact refμ σ j

end OAI.NumberTheory.Transcendence.Exponential.ME.LW
/-! # Lindemann–Weierstrass

A fixed-exponent lower bound for linear forms in exponentials with
coefficients of bounded degree, exponential in their log height.
-/


namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Finset Filter

/-- Quantitative version. -/
def LWSeparation : Prop :=
  ∀ (I : Type) [Fintype I] (a : I → qbar), Function.Injective a → ∀ d : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 ≤ h → ∀ c : I → qbar,
      (∀ i, (minpoly ℚ (c i)).natDegree ≤ d) →
      (∀ i, Arith.height (c i) ≤ h) →
      (∃ i, c i ≠ 0) →
      Real.exp (-C * (1 + h)) ≤ ‖∑ i, (c i : ℂ) * Complex.exp (a i)‖

namespace LW

variable {I : Type} [Fintype I] {K : ℕ}

def node (g : Fin K → GQ) (a : I → qbar) (j : Fin K → I) : qbar :=
  ∑ l, g l (a (j l))

def weight (g : Fin K → GQ) (c : I → qbar) (j : Fin K → I) : qbar :=
  ∏ l, g l (c (j l))

def form (a c : I → qbar) (σ : GQ) : ℂ :=
  ∑ i, (σ (c i) : ℂ) * Complex.exp (σ (a i))

lemma expand (g : Fin K → GQ) (a c : I → qbar) (σ : GQ) :
    form (node g a) (weight g c) σ = ∏ l, form a c (σ * g l) := by
  unfold form
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [weight, node, map_prod, map_sum, IntermediateField.coe_sum,
    IntermediateField.coe_prod, Complex.exp_sum, prod_mul_distrib]
  rfl

lemma unique (g : Fin K → GQ) {a c : I → qbar} (ha : Function.Injective a)
    (hc : ∃ i, c i ≠ 0) :
    ∃ j, weight g c j ≠ 0 ∧
      ∀ k, weight g c k ≠ 0 → node g a k = node g a j → k = j := by
  classical
  let S := univ.filter fun i => c i ≠ 0
  have hs : S.Nonempty := by simpa [S, Finset.Nonempty]
  have wt j : weight g c j ≠ 0 ↔ ∀ l, j l ∈ S := by
    simp [weight, prod_ne_zero_iff, S]
  let f : qbar →+ Lex (ℝ × ℝ) :=
    { toFun := fun z => toLex ((z:ℂ).re, (z:ℂ).im)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Complex.ext (congrArg (Prod.fst ∘ ofLex) h)
      (congrArg (Prod.snd ∘ ofLex) h))
  choose j hj best using fun l => exists_max_image S (fun i => f (g l (a i))) hs
  refine ⟨j, (wt j).mpr hj, fun k hk e => ?_⟩
  replace e := congrArg f e
  rw [node, node, map_sum, map_sum, sum_eq_sum_iff_of_le
    (fun l _ => best l _ ((wt k).mp hk l))] at e
  exact funext fun l => ha ((g l).injective (inj (e l (mem_univ _))))

def crude (i : ℕ) (B T : ℝ) : ℝ := 1 + i * (T * Real.exp B)

lemma symm_bound (g : Fin K → GQ) {a c : I → qbar} {B T ε : ℝ} {D L : ℕ}
    (hb : 1 ≤ B) (ht : 0 ≤ T) (hd : 0 < D)
    (ha : Function.Injective a)
    (inta : ∀ i, IsIntegral ℤ ((D:qbar) * a i))
    (refa : ∀ i, ∀ σ : GQ, ‖σ (a i)‖ ≤ B)
    (intc : ∀ i, IsIntegral ℤ (c i))
    (refc : ∀ i, ∀ σ : GQ, ‖σ (c i)‖ ≤ T)
    (hc : ∃ i, c i ≠ 0)
    (hit : ∀ σ : GQ, ∃ l, ‖form a c (σ * g l)‖ ≤ ε)
    (small : Small ((Fintype.card I)^K) D L (1 + K*B) (T^K)
      (ε * (crude (Fintype.card I) B T)^K)) :
    False := by
  have card : Fintype.card (Fin K → I) = (Fintype.card I)^K := by
    simp
  apply absurd_small (le_add_of_nonneg_right (by positivity)) hd (card.symm ▸ small)
    (node g a) (weight g c) (unique g ha hc)
  · intro j
    rw [node, Finset.mul_sum]
    apply IsIntegral.sum
    intro l _
    exact (by simpa only [map_mul, map_natCast] using (inta (j l)).map (g l))
  · intro j
    exact IsIntegral.prod _ fun l _ => (intc _).map (g l)
  · intro σ j
    rw [node, map_sum]
    apply le_trans (norm_sum_le_of_le _ (n := fun _ => B) _)
    · simp
    · exact fun l _ => refa _ (σ * g l)
  · intro σ j
    rw [weight, map_prod, norm_prod]
    apply le_trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => refc (j l) (σ * g l)))
    simp
  · intro σ
    change ‖form _ _ _‖ ≤ _
    obtain ⟨l,hl⟩ := hit σ
    rw [expand, norm_prod, ← mul_prod_erase _ _ (mem_univ l)]
    refine mul_le_mul hl ?_ (by positivity) ((norm_nonneg _).trans hl)
    apply le_trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (g := fun _ => crude (Fintype.card I) B T) _)
    · rw [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      exact pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (Nat.sub_le _ _)
    · intro k _
      unfold form crude
      apply le_trans (norm_sum_le_of_le _ (n := fun _ => T * Real.exp B) _)
      · simp
      · intro i _
        rw [norm_mul, Complex.norm_exp]
        exact mul_le_mul (refc i _) (Real.exp_le_exp.mpr
          ((Complex.re_le_norm _).trans (refa i _))) (Real.exp_pos _).le ht

lemma joint_den {d : ℕ} {A : ℝ} {a : I → qbar} (h : ∀ i, HouseDen (a i) d A) :
    ∃ D : ℕ, 0 < D ∧ (D:ℝ) ≤ A^(Fintype.card I) ∧ ∀ i, IsIntegral ℤ ((D:qbar) * a i) := by
  choose m hm hm' hi using fun i => (h i).den
  refine ⟨∏ i, m i, prod_pos (fun i _ => hm i), ?_, fun i => ?_⟩
  · rw [Nat.cast_prod]
    simpa using Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i (_ : i ∈ univ) => hm' i)
  · obtain ⟨n,e⟩ := dvd_prod_of_mem m (mem_univ i)
    rw [e, mul_comm (m i), Nat.cast_mul, mul_assoc]
    exact (isIntegral_natCast _).mul (hi i)

/-- Package the numerical inequality for general coefficient bound A. -/
def Inequality (i K D L : ℕ) (B A ε : ℝ) : Prop :=
  Small (i^K) D L (1 + K*B) ((A^i * A)^K)
    (A^i * ε * (crude i B (A^i * A))^K)

lemma fixed_bound {a c : I → qbar} {d D L : ℕ} {B A ε : ℝ}
    (hb : 1 ≤ B) (hd : 0 < D)
    (ha : Function.Injective a)
    (ba : ∀ i, HouseDen (a i) d B)
    (inta : ∀ i, IsIntegral ℤ ((D:qbar) * a i))
    (bc : ∀ i, HouseDen (c i) d A)
    (hc : ∃ i, c i ≠ 0)
    (small : Inequality (Fintype.card I)
      (d^(Fintype.card (I ⊕ I))) D L B A ε) :
    ε ≤ ‖∑ i, (c i : ℂ) * Complex.exp (a i)‖ := by
  obtain ⟨g,hg⟩ := Shared.exists_galois_list (Sum.elim a c)
    (d^(Fintype.card (I ⊕ I))) (by
      rw [← card_univ, ← prod_const]
      apply Finset.prod_le_prod
      rintro (i|i) _
      · exact (ba i).degree
      · exact (bc i).degree)
  obtain ⟨m,hm,bm,int⟩ := joint_den bc
  obtain ⟨i,hi⟩ := hc
  have : 1 ≤ A := (bc i).one_le
  by_contra! bad
  refine symm_bound g hb ?_ hd ha inta (fun i => (ba i).house)
    (c := fun i => m * c i) int ?_ ?_ ?_ small
  · positivity
  · intro j σ
    rw [map_mul, map_natCast, norm_mul, Param.norm_qbar_natCast]
    exact mul_le_mul bm ((bc j).house σ) (norm_nonneg _) (by positivity)
  · exact ⟨i, mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') hi⟩
  · intro σ
    obtain ⟨l,hl⟩ := hg σ.symm
    refine ⟨l, ?_⟩
    have fix j : (σ * g l) (Sum.elim a c j) = Sum.elim a c j :=
      (congrArg σ (hl j).symm).trans (σ.apply_symm_apply _)
    have fixa j : (σ * g l) (a j) = a j := fix (.inl j)
    have fixc j : (σ * g l) (c j) = c j := fix (.inr j)
    simp only [form, fixa, map_mul, map_natCast, fixc, IntermediateField.coe_mul,
      show ((m:qbar):ℂ) = m from map_natCast qbar.val _, mul_assoc,
      ← Finset.mul_sum, norm_mul, Complex.norm_natCast]
    exact mul_le_mul bm bad.le (norm_nonneg _) (by positivity)

lemma finite_bounds (a : I → qbar) :
    ∃ d : ℕ, ∃ H : ℝ, 0 ≤ H ∧
      (∀ i, (minpoly ℚ (a i)).natDegree ≤ d) ∧ (∀ i, Arith.height (a i) ≤ H) := by
  obtain ⟨d,hd⟩ := (Set.finite_range fun i => (minpoly ℚ (a i)).natDegree).bddAbove
  obtain ⟨H,hH⟩ := (Set.finite_range fun i => Arith.height (a i)).bddAbove
  exact ⟨d, max H 0, le_max_right .., fun i => hd (Set.mem_range_self i),
    fun i => le_max_of_le_left (hH (Set.mem_range_self i))⟩

end LW

def LWEstimates : Prop :=
  ∀ i K D d : ℕ, 0 < i → 0 < K → 0 < D → 0 < d → ∀ B : ℝ, 1 ≤ B →
    ∀ᶠ p : Param in large, LW.Inequality i K D p.L B
      (Real.exp ((d+1 : ℝ) * p.budget)) p.precision

theorem LWSeparation.assemblyStep (height : HeightInput) (est : LWEstimates) :
    LWSeparation := by
  intro I _ a ha n
  cases isEmpty_or_nonempty I with
  | inl _ => exact ⟨1, one_pos, fun _ _ _ _ _ ⟨i,_⟩ => isEmptyElim i⟩
  | inr _ =>
    obtain ⟨d', H, hH, deg, lev⟩ := LW.finite_bounds a
    let d := d' + n + 1
    have hd : 0 < d := Nat.succ_pos _
    let B := Real.exp ((d+1 : ℝ) * H)
    have hb : 1 ≤ B := Real.one_le_exp_iff.mpr (by positivity)
    have ba i : HouseDen (a i) d B := height.bound _ _ ((deg i).trans (by omega)) _ (lev i)
    obtain ⟨D,hD,_,int⟩ := LW.joint_den ba
    obtain ⟨C,hC,h⟩ := Param.select
      (est (Fintype.card I) (d^(Fintype.card (I ⊕ I))) D d Fintype.card_pos
        (pow_pos hd _) hD hd B hb) 1
    refine ⟨C, hC, fun h' hh c hdeg hlev hc => ?_⟩
    obtain ⟨p, small, lev', le⟩ := h h' hh
    rw [mul_one] at le
    exact le.trans (LW.fixed_bound hb hD ha ba int (fun i =>
      height.bound _ _ ((hdeg i).trans (by omega)) _ ((hlev i).trans lev')) hc small)

theorem LindemannWeierstrass.assemblyStep (sep : LWSeparation) :
    LindemannWeierstrass := by
  apply linearIndependent_iff'.mpr
  intro s g h i hi
  by_contra ne
  obtain ⟨d,H,hH,deg,lev⟩ := LW.finite_bounds (fun j : s => g j)
  obtain ⟨C,_,bound⟩ := sep s Subtype.val Subtype.val_injective d
  have le := bound H hH _ deg lev ⟨⟨i,hi⟩,ne⟩
  rw [← s.sum_attach] at h
  change _ ≤ ‖∑ j ∈ s.attach, g j • Complex.exp (j : qbar)‖ at le
  rw [h, norm_zero] at le
  exact (Real.exp_pos _).not_ge le

theorem ExpSeparation.assemblyStep (height : HeightInput) (sep : LWSeparation) :
    ExpSeparation := by
  intro α hα d
  let a : Bool → qbar := fun b => cond b α 0
  obtain ⟨C,hC,bound⟩ := sep Bool a
    (by rintro (_|_) (_|_) <;> simp [a,hα,Ne.symm hα])
    (max d (minpoly ℚ (-1:qbar)).natDegree)
  have hn := height.nonneg (-1)
  refine ⟨C * (1 + Arith.height (-1:qbar)), by positivity, fun κ hκ => ?_⟩
  have hk := height.nonneg κ
  have le := bound (Arith.height (-1:qbar) + Arith.height κ) (by positivity)
    (fun b => cond b (-1) κ)
    (by rintro (_|_); exact le_max_of_le_left hκ; exact le_max_right ..)
    (by rintro (_|_) <;> simp [hn,hk])
    ⟨true, by simp⟩
  refine le_trans ?_ (le.trans ?_)
  · apply Real.exp_le_exp.mpr
    linear_combination C * Arith.height κ * hn
  · rw [norm_sub_rev]
    simp [a, sub_eq_add_neg, add_comm]

end OAI.NumberTheory.Transcendence.Exponential.ME
