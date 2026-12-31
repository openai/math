module

public import OAI.NumberTheory.Langlands.PNT.Hat.HatSum
public import OAI.NumberTheory.Langlands.PNT.Size.HatAverage
public import OAI.NumberTheory.Langlands.PNT.PNTEuler
import OAI.NumberTheory.Langlands.PNT.Powers

/-!
Bounding the difference between the prime sum smoothed with our trapezoid
and desired prime sums.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.PNT.EulerEst
open Real Finset
variable {K : Type} [Field K] [NumberField K]
local notation "P" => FinPlace K × ℕ+
local notation "n" => Module.finrank ℚ K

def powers (K : Type) [Field K] [NumberField K] : Size (FinPlace K × ℕ+) where
  q p := p.1.q ^ (p.2 : ℕ)
  two_le p := p.1.one_lt_q.trans_le (Nat.le_self_pow p.2.pos.ne' _)
  finite N := by
    have hf : {k : ℕ+ | (k : ℕ) ≤ N}.Finite :=
      (Set.finite_Iic N).preimage Subtype.val_injective.injOn
    refine (((ideals K).finite N).prod hf).subset ?_
    intro p (hp : p.1.q ^ (p.2 : ℕ) ≤ N)
    exact ⟨(Nat.le_self_pow p.2.pos.ne' _).trans hp,
      (Nat.lt_pow_self p.1.one_lt_q).le.trans hp⟩

lemma L_pow (p : P) : (powers K).L p = primeTimeK p := by
  simp [powers, Size.L, primeTimeK, FinPlace.logNorm, Real.log_pow]

lemma time_one (v : FinPlace K) : primeTimeK (v, 1) = v.logNorm := by simp [primeTimeK]

def term (D : EulerData K) (τ : ℝ) (p : P) : ℂ :=
  p.1.logNorm * D.coeff p * Complex.exp (Complex.I * τ * primeTimeK p)

def weight (D : EulerData K) (τ : ℝ) (v : FinPlace K) : ℂ :=
  primeCoeff D v * Complex.exp (Complex.I * τ * v.logNorm)

lemma weight_zero (D : EulerData K) : weight D 0 = primeCoeff D := by
  funext v; simp [weight]

def psi (D : EulerData K) (τ : ℝ) : ℝ → ℂ := (powers K).partialSum (term D τ)

def theta (D : EulerData K) (τ T : ℝ) : ℂ := (ideals K).theta (weight D τ) (exp T)

def smooth (D : EulerData K) (H : Hat) (τ : ℝ) : ℂ :=
  ∑' p, H.f (primeTimeK p) • term D τ p

lemma smooth_avg (D : EulerData K) (H : Hat) (τ : ℝ) :
    (H.t-H.s) • smooth D H τ = ∫ u in H.s..H.t, psi D τ u := by
  simp [psi, (powers K).average_partialSum, smooth, L_pow]

lemma map_norm_le {α : Type*} {s : Multiset α} {f : α → ℂ} {B : ℝ}
    (h : ∀ x ∈ s, ‖f x‖ ≤ B) : ‖(s.map f).sum‖ ≤ s.card * B := by
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  refine (Multiset.sum_le_card_nsmul _ B ?_).trans (by simp)
  intro y hy; obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
  exact h x hx

variable {D : EulerData K} {R : ℕ} (hD : D.Tempered) (hR : ∀ v, (D.roots v).card ≤ R)
  (τ : ℝ) {T : ℝ}

lemma term_one (v : FinPlace K) :
    term D τ (v,1) = v.logNorm • weight D τ v := by
  simp [term, weight, primeCoeff, EulerData.coeff, time_one, Complex.real_smul, mul_assoc]

include hD hR

lemma coeff_le (p : P) : ‖D.coeff p‖ ≤ R := by
  refine (map_norm_le (B := 1) ?_).trans (by simpa using hR p.1)
  intro α hα
  rw [norm_pow]
  refine pow_le_one₀ (norm_nonneg _) ?_
  simpa using hD.growth.norm_le p.1 α hα

lemma term_le (p : P) : ‖term D τ p‖ ≤ R * p.1.logNorm := by
  rw [term, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg p.1.logNorm_pos.le,
    Complex.norm_exp, mul_comm (R : ℝ)]
  simpa using mul_le_mul_of_nonneg_left (coeff_le hD hR p) p.1.logNorm_pos.le

lemma powers_le {s : Finset P} (hT : 0 ≤ T) {r : ℕ} (hr : 0 < r)
    (hk : ∀ p ∈ s, r ≤ (p.2 : ℕ)) (ht : ∀ p ∈ s, primeTimeK p ≤ T) :
    ∑ p ∈ s, ‖term D τ p‖ ≤ R * n * (8 * r * exp (T / r)) := by
  refine (sum_le_sum fun p _ => term_le hD hR τ p).trans ?_
  rw [← mul_sum, mul_assoc]
  exact mul_le_mul_of_nonneg_left (power_sum_time hT hr Prod.fst (fun p : P => (p.2 : ℕ))
    (fun _ _ _ _ e => Prod.ext (Prod.mk.inj e).1 (Subtype.ext (Prod.mk.inj e).2)) hk ht)
      (by positivity)

lemma diff_le (hT : 0 ≤ T) :
    ‖psi D τ T - theta D τ T‖ ≤ 16 * n * R * exp (T/2) := by
  let s := (powers K).through (exp T)
  have mem (v : FinPlace K) :
      (v, (1 : ℕ+)) ∈ s ↔ v ∈ (ideals K).through (exp T) := by
    rw [(powers K).mem_through_exp, (ideals K).mem_through_exp, L_pow, time_one]; rfl
  have he : ∑ p ∈ s with p.2 = 1, term D τ p = theta D τ T := by
    symm
    refine sum_bij (fun v _ => (v, (1 : ℕ+))) (fun v hv =>
      mem_filter.mpr ⟨(mem v).mpr hv, rfl⟩) (fun _ _ _ _ e => (Prod.mk.inj e).1)
        ?_ (fun v _ => (term_one τ v).symm)
    rintro ⟨v,k⟩ hp
    obtain ⟨hp, rfl : k = 1⟩ := mem_filter.mp hp
    exact ⟨v, (mem v).mp hp, rfl⟩
  rw [psi, Size.partialSum, ← sum_filter_add_sum_filter_not s (fun p => p.2 = 1), he,
    add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ((powers_le hD hR τ hT (r := 2) (by decide) ?_ ?_).trans ?_)
  · intro p hp
    exact lt_of_le_of_ne p.2.pos (fun e => (mem_filter.mp hp).2 (Subtype.ext e.symm))
  · intro p hp
    rw [← L_pow]
    exact (powers K).mem_through_exp.mp (mem_filter.mp hp).1
  · push_cast; exact le_of_eq (by ring)

lemma transition_le (p : Hat.Scales) (h₁ : p.S ≤ T) (h₂ : T ≤ p.hat.t) :
    ‖theta D τ T - theta D τ p.S‖ ≤ 2 * n * R * p.E * (1+p.S) := by
  classical
  let s := (ideals K).through (exp T) \ (ideals K).through (exp p.S)
  have delta : exp T - exp p.S + 1 ≤ 2 * p.E := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (p.hat.s-p.hat.t))
      (exp_pos p.hat.t).le
    rw [← exp_add, add_sub_cancel, ← neg_sub, p.width] at h
    change _ ≤ exp p.S at h
    linarith [p.tail_le, p.one_le_E, exp_le_exp.mpr h₂]
  have hc : (s.card : ℝ) ≤ n * (2 * p.E) := by
    refine (card_places_Ioc (exp_pos _).le (exp_le_exp.mpr h₁) ?_).trans
      (mul_le_mul_of_nonneg_left delta (by positivity))
    intro v hv
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hv
    rw [(ideals K).mem_through] at ha hb
    exact ⟨lt_of_not_ge hb, ha⟩
  rw [theta, theta, Size.theta, Size.theta, ← sum_sdiff ((ideals K).through_mono
    (exp_le_exp.mpr h₁)), add_sub_cancel_right]
  calc
    _ ≤ ∑ _v ∈ s, (R : ℝ) * (1+p.S) := by
      apply norm_sum_le_of_le; intro v hv
      rw [show (ideals K).L v = v.logNorm from rfl, ← term_one]
      have := (ideals K).mem_through_exp.mp (mem_sdiff.mp hv).1
      exact (term_le hD hR τ (v,1)).trans
        (mul_le_mul_of_nonneg_left (this.trans (h₂.trans p.t_le)) (by positivity))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have := p.S_nonneg
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

open intervalIntegral

lemma smooth_le (p : Hat.Scales) :
    ‖smooth D p.hat τ - theta D τ p.S‖ ≤ 18 * n * R * p.E * (1+p.S) := by
  have hp := p.S_nonneg
  have hE := p.E_pos
  have d := sub_pos.mpr p.hat.lt
  apply le_of_mul_le_mul_left _ d
  rw [← Real.norm_of_nonneg d.le, ← norm_smul, Real.norm_of_nonneg d.le, smul_sub,
    smooth_avg, ← integral_const, ← integral_sub (f := psi D τ)
      ((powers K).intervalIntegrable_partialSum (term D τ) p.hat.lt.le) intervalIntegrable_const]
  refine (norm_integral_le_of_norm_le_const (C := 18 * n * R * p.E * (1+p.S)) ?_).trans
    (by rw [abs_of_pos d]; exact le_of_eq (by ring))
  rw [Set.uIoc_of_le p.hat.lt.le]
  intro u hu
  have ue : exp (u/2) ≤ p.E * (1+p.S) := by
    refine le_trans ?_ (le_mul_of_one_le_right hE.le (by linarith))
    rw [Hat.Scales.E, exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right p.hσ (show 0 ≤ 1+p.S by positivity), hu.2,
      p.t_le]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (theta D τ u) _).trans
    ((add_le_add ((diff_le hD hR τ (hp.trans hu.1.le)).trans
      (mul_le_mul_of_nonneg_left ue (by positivity))) (transition_le hD hR τ p hu.1.le hu.2)).trans_eq
      (by ring))


lemma integrated_le (H : Hat) :
    ‖(H.t-H.s) • smooth D H τ - ∫ u in H.s..H.t, theta D τ u‖ ≤
      32 * n * R * exp (H.t/2) := by
  rw [smooth_avg, ← integral_sub (f := psi D τ) (g := theta D τ)
    ((powers K).intervalIntegrable_partialSum _ H.lt.le)
    ((ideals K).intervalIntegrable_theta _ H.lt.le)]
  have hd (u : ℝ) : HasDerivAt (fun x : ℝ => 32 * n * R * exp (x/2))
      (16 * n * R * exp (u/2)) u := by
    rw [show 16 * (n : ℝ) * R * exp (u/2) =
      32 * n * R * (exp (u/2) * (1/2)) by ring]
    exact (((hasDerivAt_id' u).div_const 2).exp).const_mul _
  have hc : Continuous (fun u => 16 * n * R * exp (u/2)) := by fun_prop
  refine (norm_integral_le_of_norm_le H.lt.le (Filter.Eventually.of_forall fun u hu =>
    diff_le hD hR τ (by linarith [hu.1, H.hs])) (hc.intervalIntegrable ..)).trans ?_
  rw [integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.intervalIntegrable ..)]
  exact sub_le_self _ (by positivity)

end OAI.NumberTheory.Langlands.PNT.EulerEst
