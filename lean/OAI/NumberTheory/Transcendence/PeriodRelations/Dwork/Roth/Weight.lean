module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Dwork.Roth.Wronskian
public import OAI.NumberTheory.Transcendence.Fields.Automorphism
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.CoeffsSubring
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Weight

Elementary costs for polynomials with algebraic integer coefficients,
including the Wronskians used in the index estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Dwork.Roth

open MvPolynomial

open Real (exp)
open scoped MvPolynomialNorm

abbrev GalC := ℂ ≃ₐ[ℚ] ℂ

lemma fixed_integer {z : ℂ} (hz : IsIntegral ℤ z)
    (h : ∀ σ : GalC, σ z = z) : ∃ n : ℤ, (n : ℂ) = z := by
  obtain ⟨q,rfl⟩ := (Fields.fixed_iff ℚ z).mp h
  have hq : IsIntegral ℤ q :=
    isIntegral_algebraMap_iff.mp hz
  obtain ⟨n,rfl⟩ := (IsIntegrallyClosed.isIntegral_iff).mp hq
  exact ⟨_, (map_intCast (algebraMap ℚ ℂ) n).symm⟩

lemma finite_conj {z : ℂ} (hz : IsAlgebraic ℚ z) :
    (Set.range fun σ : GalC => σ z).Finite := by
  obtain ⟨p,hp,hz⟩ := hz
  apply (p.rootSet_finite ℂ).subset
  rintro _ ⟨σ,rfl⟩
  rw [Polynomial.mem_rootSet_of_ne hp]
  change Polynomial.aeval (σ.toAlgHom z) p = 0
  rw [Polynomial.aeval_algHom_apply, hz, map_zero]

lemma tiny_zero {z : ℂ} (hz : IsIntegral ℤ z) (h : ∀ σ : GalC, ‖σ z‖ < 1) : z = 0 := by
  classical
  by_contra ne
  let s := (finite_conj (hz.tower_top (A := ℚ)).isAlgebraic).toFinset
  have mem {x} : x ∈ s ↔ ∃ σ : GalC, σ z = x := Set.Finite.mem_toFinset _
  have inv (σ : GalC) {x} (hx : x ∈ s) : σ x ∈ s :=
    let ⟨τ,hτ⟩ := mem.mp hx
    mem.mpr ⟨τ.trans σ, congrArg σ hτ⟩
  have hp : IsIntegral ℤ (∏ x ∈ s, x) := IsIntegral.prod _ fun x hx => by
    obtain ⟨τ,rfl⟩ := mem.mp hx
    exact hz.map (τ.restrictScalars ℤ)
  obtain ⟨n,hn⟩ := fixed_integer hp (by
    intro σ
    rw [map_prod]
    exact Finset.prod_bijective σ σ.bijective
      (fun x => ⟨inv σ, fun h => by simpa using inv σ.symm h⟩)
      (fun _ _ => rfl))
  have hx (x) (hx : x ∈ s) : x ≠ 0 ∧ ‖x‖ < 1 := by
    obtain ⟨σ,rfl⟩ := mem.mp hx
    exact ⟨σ.injective.ne ne |>.trans_eq (map_zero σ), h σ⟩
  have lt : ‖(n : ℂ)‖ < 1 := by
    rw [hn, norm_prod, ← Finset.prod_const_one (s := s)]
    exact Finset.prod_lt_prod₀ (fun x g => norm_pos_iff.mpr (hx x g).1)
      (fun x g => (hx x g).2.le) ⟨z,mem.mpr ⟨1,rfl⟩, h 1⟩
  have : |n| < 1 := by exact_mod_cast (show |(n : ℝ)| < 1 by simpa using lt)
  obtain rfl : n = 0 := by simpa using this
  exact Finset.prod_ne_zero_iff.mpr (fun x g => (hx x g).1) (hn.symm.trans Int.cast_zero)

variable {I : Type}

abbrev ic : Subring ℂ := (integralClosure ℤ ℂ).toSubring
abbrev icP (I : Type) : Subring (P I) := coeffsSubring I ic

/-- Bounds on degree in each variable and coefficient weight. -/
structure Weight (p : P I) (D : I → ℕ) (H : ℝ) : Prop where
  int : p ∈ icP I
  deg (i) : p.degreeOf i ≤ D i
  norm (σ : GalC) : ‖map σ.toRingEquiv.toRingHom p‖ ≤ exp H

variable {p q : P I} {D E : I → ℕ} {H K : ℝ}

namespace Weight

lemma mono (hp : Weight p D H) (d : D ≤ E) (h : H ≤ K) : Weight p E K :=
  ⟨hp.int, fun i => (hp.deg i).trans (d i),
   fun σ => (hp.norm σ).trans (Real.exp_le_exp.mpr h)⟩

lemma zero : Weight (0 : P I) D H :=
  ⟨(icP I).zero_mem, by simp, by simp [Real.exp_nonneg]⟩

lemma monomial {n : I →₀ ℕ} {z : ℂ} (hi : z ∈ ic) (hd : ∀ i, n i ≤ D i)
    (hn : ∀ σ : GalC, ‖σ z‖ ≤ exp H) :
    Weight (monomial n z) D H := by
  refine ⟨monomial_mem_coeffsSubring.mpr hi, fun i => ?_, fun σ => ?_⟩
  · classical
    rw [degreeOf_le_iff]
    intro k hk
    simp [mem_support_iff, coeff_monomial] at hk
    exact hk.1 ▸ hd i
  · rw [map_monomial, norm_monomial]
    exact hn σ

lemma scalar {z : ℂ} (hi : z ∈ ic) (hn : ∀ σ : GalC, ‖σ z‖ ≤ exp H) :
    Weight (C z) D H :=
  monomial (n := 0) hi (fun _ => Nat.zero_le _) hn

lemma one : Weight (1 : P I) D 0 := scalar (z := 1) ic.one_mem (by simp)

lemma neg (hp : Weight p D H) : Weight (-p) D H :=
  ⟨(icP I).neg_mem hp.int, fun i => by simpa using hp.deg i,
    fun σ => by simpa using hp.norm σ⟩

lemma mul (hp : Weight p D H) (hq : Weight q E K) : Weight (p*q) (D+E) (H+K) := by
  refine ⟨(icP I).mul_mem hp.int hq.int,
    fun i => (degreeOf_mul_le ..).trans (Nat.add_le_add (hp.deg i) (hq.deg i)),
    fun σ => ?_⟩
  rw [Real.exp_add, map_mul]
  exact (norm_mul_le ..).trans
    (mul_le_mul (hp.norm σ) (hq.norm σ) (norm_nonneg _) (Real.exp_nonneg _))

variable {J : Type} {s : Finset J} {f : J → P I}

lemma prod {d : J → I → ℕ} {k : J → ℝ} (h : ∀ j ∈ s, Weight (f j) (d j) (k j)) :
    Weight (∏ j ∈ s, f j) (∑ j ∈ s, d j) (∑ j ∈ s, k j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.sum_insert hj]
    exact mul (h j (by simp)) (ih fun x hx => h x (by simp [hx]))

lemma sum (h : ∀ j ∈ s, Weight (f j) D H) (card : s.card ≤ exp K) :
    Weight (∑ j ∈ s, f j) D (K+H) := by
  refine ⟨(icP I).sum_mem (fun j hj => (h j hj).int),
    fun i => (degreeOf_sum_le ..).trans (Finset.sup_le (fun j hj => (h j hj).deg i)),
    fun σ => ?_⟩
  rw [map_sum, Real.exp_add]
  refine (norm_sum_le ..).trans ((Finset.sum_le_sum (fun j hj => (h j hj).norm σ)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  gcongr

lemma det [Fintype J] [DecidableEq J] (M : Matrix J J (P I))
    (h : ∀ i j, Weight (M i j) D H) :
    Weight M.det (Fintype.card J • D)
      (Fintype.card J * (H + Fintype.card J)) := by
  let r := Fintype.card J
  rw [Matrix.det_apply, mul_add, add_comm]
  apply sum
  · intro π _
    have hw := prod (fun j (_ : j ∈ Finset.univ) => h (π j) j)
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul (α := ℝ)] at hw
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e|e
    · simpa [e]
    · simpa [e] using hw.neg
  · rw [Finset.card_univ, Fintype.card_perm, Real.exp_nat_mul]
    refine le_trans (b := (r:ℝ)^r) (by exact_mod_cast Nat.factorial_le_pow r) ?_
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _ |>.trans' (by linarith)) _

private lemma read_off (hp : Weight p D H) (m : I →₀ ℕ)
    (h : ∀ n ∈ q.support, ∃ c ∈ ic, coeff n q = c * coeff (n+m) p ∧
      ∀ σ : GalC, ‖σ c‖ ≤ exp K) : Weight q D (H+K) := by
  classical
  have hs {n} (hn : n ∈ q.support) : n+m ∈ p.support := by
    obtain ⟨_,_,e,-⟩ := h n hn
    unfold MvPolynomial.coeff at e
    exact mem_support_iff.mpr
      (mul_ne_zero_iff.mp (e ▸ mem_support_iff.mp hn)).2
  refine ⟨fun n => ?_, fun i => ?_, fun σ => ?_⟩
  · by_cases he : coeff n q = 0
    · rw [he]
      exact ic.zero_mem
    obtain ⟨c,hc,e,-⟩ := h n (mem_support_iff.mpr he)
    rw [e]
    exact ic.mul_mem hc (hp.int _)
  · rw [degreeOf_le_iff]
    intro n hn
    exact le_trans (Nat.le_add_right ..) ((degreeOf_le_iff ..).mp (hp.deg i) _ (hs hn))
  · rw [add_comm, Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp.norm σ) (Real.exp_nonneg _))
    rw [norm_eq_sum_of_support_subset (s := q.support) (support_map_subset ..),
      norm_eq_sum_of_support_subset (s := p.support) (support_map_subset ..)]
    rw [Finset.mul_sum]
    have hsub : q.support.image (· + m) ⊆ p.support := by
      intro n hn
      obtain ⟨_,h',rfl⟩ := Finset.mem_image.mp hn
      exact hs h'
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity))
    rw [Finset.sum_image (add_left_injective m).injOn]
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨_,_,e,g⟩ := h n hn
    unfold MvPolynomial.coeff at e ⊢
    rw [coeff_map, e, map_mul, coeff_map, norm_mul]
    exact mul_le_mul_of_nonneg_right (g σ) (norm_nonneg _)

lemma slice {S T : Finset I} (hp : Uses S p) (hq : Uses T q) (hd : Disjoint S T)
    (h : Weight (p*q) D H) (hne : q ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ Weight (z • p) D H := by
  obtain ⟨m,hm⟩ : ∃ m, coeff m q ≠ 0 := by
    by_contra! g
    exact hne (MvPolynomial.ext _ _ (fun m => by simp [g]))
  refine ⟨_, hm, ?_⟩
  rw [← add_zero H]
  apply h.read_off m
  intro n hn
  rw [mem_support_iff, coeff_smul, smul_eq_mul] at hn
  have hn' := hp n (mem_support_iff.mpr (mul_ne_zero_iff.mp hn).2)
  exact ⟨1,ic.one_mem, by rw [hp.coeff hq hd hn' (hq m (mem_support_iff.mpr hm)),
    MvPolynomial.coeff, coeff_smul, smul_eq_mul, one_mul, mul_comm], by simp⟩

end Weight

def mass [Fintype I] (D : I → ℕ) : ℝ := ∑ i, (D i : ℝ)

lemma Weight.jet [Fintype I] (hp : Weight p D H) (m : I →₀ ℕ) :
    Weight (hasse m p) D (H + mass D) := by
  refine hp.read_off m (fun n hn =>
    ⟨_, natCast_mem ic _, coeff_hasse .., fun σ => ?_⟩)
  simpa only [map_natCast, Complex.norm_natCast] using calc
    ((n+m).choose m : ℝ) ≤ 2 ^ (n+m).degree := by exact_mod_cast Finsupp.choose_le_two_pow ..
    _ ≤ (exp 1) ^ (n+m).degree :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _
    _ ≤ exp (mass D) := by
      rw [← Real.exp_nat_mul, mul_one, Real.exp_le_exp, Finsupp.degree_eq_sum,
        Nat.cast_sum]
      exact Finset.sum_le_sum fun i _ => Nat.cast_le.mpr
        ((degreeOf_le_iff ..).mp (hp.deg i) _ (mem_support_of_mem_support_hasse hn))

lemma icP_shift (hp : p ∈ icP I) {x : I → ℂ} (hx : ∀ i, x i ∈ ic) :
    translate x p ∈ icP I :=
  bind₁_mem_coeffsSubring hp (fun i => (icP I).add_mem
    (C_mem_coeffsSubring.mpr (hx i)) (X_mem_coeffsSubring i))

private lemma cost_mul (i : I) (z : ℂ) (hz : 1 ≤ ‖z‖) (m : ℕ) (q : P I) :
    (‖z‖ - 1)^m * ‖q‖ ≤ ‖(X i - C z)^m * q‖ := by
  have h (p : P I) : (‖z‖ - 1) * ‖p‖ ≤ ‖(X i - C z)*p‖ := by
    rw [sub_mul, one_mul, sub_mul, norm_sub_rev, ← smul_eq_C_mul]
    have := norm_mul_le (X i) p
    rw [norm_X, one_mul] at this
    rw [← norm_smul]
    exact (sub_le_sub_left this _).trans (norm_sub_norm_le ..)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
    exact (mul_le_mul_of_nonneg_left ih (by linarith)).trans (h _)

lemma big_norm (hp : p ∈ icP I) (hn : p ≠ 0) :
    ∃ σ : GalC, 1 ≤ ‖map σ.toRingEquiv.toRingHom p‖ := by
  by_contra! h
  apply hn
  ext n
  change MvPolynomial.coeff n p = 0
  exact tiny_zero (hp n) (fun σ => by
    simpa only [MvPolynomial.coeff, coeff_map] using! (norm_coeff_le n _).trans_lt (h σ))

/-- Control one order of vanishing using integrality. -/
lemma Weight.vanish (hp : Weight p D H) (hn : p ≠ 0)
    {x : I → ℂ} (hx : ∀ i, x i ∈ ic)
    (i : I) (R : ℝ) (hr : ∀ σ : GalC, exp R ≤ ‖σ (x i)‖ - 1) :
    ∃ n ∈ (translate x p).support, (n i:ℝ) * R ≤ H := by
  classical
  let t := translate x p
  have he : translate (-x) t = p := by simp [t, translate_translate]
  have hne : t.support.Nonempty := by
    simpa using show t ≠ 0 by intro h; exact hn (he.symm.trans (by rw [h,map_zero]))
  obtain ⟨n,hn',hmin⟩ := t.support.exists_min_image (fun n => n i) hne
  let a := Finsupp.single i (n i)
  let u := ∑ m ∈ t.support, MvPolynomial.monomial (m - a) (coeff m t)
  let q := translate (-x) u
  have ht : X i ^ n i * u = t := by
    refine Eq.trans ?_ (t.as_sum.symm)
    unfold u
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have gm : a ≤ m := Finsupp.single_le_iff.mpr (hmin m hm)
    have g : (X i ^ n i : P I) = MvPolynomial.monomial a 1 := by simp [a, monomial_eq]
    rw [g, monomial_mul_monomial, add_tsub_cancel_of_le gm, one_mul]
  have hpq : (X i - C (x i))^n i * q = p := by
    rw [← ht, map_mul, map_pow, translate_X, Pi.neg_apply, map_neg, add_comm (-_)] at he
    rw [sub_eq_add_neg]
    exact he
  have hi : q ∈ icP I := by
    apply icP_shift _ (fun j => ic.neg_mem (hx j))
    have gt := icP_shift hp.int hx
    exact (icP I).sum_mem (fun m _ => monomial_mem_coeffsSubring.mpr (gt m))
  obtain ⟨σ,hσ⟩ := big_norm hi (fun g => hn (hpq.symm.trans (by rw [g,mul_zero])))
  have h := hr σ
  refine ⟨n,hn', Real.exp_le_exp.mp (le_trans ?_ (hp.norm σ))⟩
  rw [Real.exp_nat_mul, ← hpq, map_mul, map_pow, map_sub, map_X, map_C]
  refine le_trans ?_ (cost_mul i (σ (x i)) (by linarith [Real.exp_pos R]) _ _)
  conv_lhs => rw [← mul_one ((exp R) ^ _)]
  exact mul_le_mul (pow_le_pow_left₀ (Real.exp_pos R).le h _) hσ
    zero_le_one (pow_nonneg ((Real.exp_pos R).le.trans h) _)

end OAI.NumberTheory.Transcendence.PeriodRelations.Dwork.Roth
