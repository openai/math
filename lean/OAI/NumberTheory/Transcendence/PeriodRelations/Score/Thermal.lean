module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Score.Bounds
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Bounds
public import OAI.NumberTheory.Transcendence.Schanuel.Places.ConicProfile

/-!
# Thermal comparison on scored tensors

Following MH §B7. A thermal price of the exponentially weighted tensor
has the same sector formula as the cold fee, except with the plain
thermal price in place of the plain cold price. In particular,
`thermal_upper` compares them quantitatively.
`bath_bridge` lifts the bath lower bound to scored tensors, sectorwise.
`bath_abs` gives a two-sided estimate in mean.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

open Schanuel Schanuel.ThermalPrice
open scoped Matrix

/-- Apply the exponential diagonal weights. -/
def weigh (t : ℝ) (T : X → ℂ) (s : X → ℝ) : X → ℂ :=
  fun x => (Real.exp (s x / t) : ℂ) * T x

variable {t : ℝ} {L : Layout S X} {s : X → ℝ} {T : X → ℂ} {n : ℕ}

lemma weigh_apply (t : ℝ) (T : X → ℂ) (s : X → ℝ) (x) :
    weigh t T s x = (Real.exp (s x / t) : ℂ) * T x := rfl

@[simp] lemma weigh_apply_eq_zero (x) : weigh t T s x = 0 ↔ T x = 0 := by
  rw [weigh_apply, mul_eq_zero]
  simp only [Complex.ofReal_eq_zero, Real.exp_ne_zero, false_or]

@[simp] lemma weigh_eq_zero : weigh t T s = 0 ↔ T = 0 := by simp [funext_iff]

lemma weigh_plain (t : ℝ) (T : X → ℂ) : weigh t T 0 = T := by ext; simp [weigh]

lemma tpow_weigh (t : ℝ) (T : X → ℂ) (s) (n) :
    tpow (weigh t T s) n = weigh t (tpow T n) (total s n) := by
  ext x
  simp only [tpow_apply, weigh_apply, Finset.prod_mul_distrib, total,
    Finset.sum_div, Real.exp_sum, Complex.ofReal_prod]

lemma piece_map {K F : Type} [CommSemiring K] [CommSemiring F]
    {H : Type*} [FunLike H K F] [RingHomClass H K F]
    [Finite X] (σ : H) (T : X → K) (q : Sector L n) :
    σ ∘ piece q T = piece q (σ ∘ T) := by
  funext x
  simp [piece, mask, apply_ite σ]

variable [Fintype X] [Nonempty X]

lemma piece_weigh (hs : IsScore L s) (t : ℝ) (T : X → ℂ) (q : Sector L n) :
    piece q (weigh t T s) =
    (Real.exp (total s n (sample q) / t) : ℂ) • piece q T := by
  rw [piece, tpow_weigh]
  ext x
  rw [Pi.mul_apply, weigh_apply, mul_assoc, Pi.smul_apply]
  change _ * piece q T x = _ * piece q T x
  by_cases h : piece q T x = 0
  · simp [h]
  rw [total_piece hs h]

lemma piece_weigh_eq_zero (hs : IsScore L s) (q : Sector L n) :
    piece q (weigh t T s) = 0 ↔ piece q T = 0 := by
  rw [piece_weigh hs, smul_eq_zero]
  simp only [Complex.ofReal_eq_zero, Real.exp_ne_zero, false_or]

variable {A : Layout Plane X}

lemma thermal_piece_weigh (P : Thermal t) (hs : IsScore A s) (T : X → ℂ) (q : Sector A n) :
    P.ρ (A.pow n) (piece q (weigh t T s)) =
      P.ρ (A.pow n) (piece q T) * Real.exp (total s n (sample q)) := by
  rw [piece_weigh hs, P.smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    ← Real.exp_mul, div_mul_cancel₀ _ P.tpos.ne', mul_comm]

lemma thermal_piece_le (P : Thermal t) (hs : IsScore A s)
    (q : Sector A n) (T : X → ℂ) :
    P.ρ (A.pow n) (piece q T) * Real.exp (total s n (sample q)) ≤
      P.ρ A (weigh t T s) ^ n := by
  rw [← thermal_piece_weigh P hs T q, ← P.pow, piece, mul_comm]
  exact P.mask (mask_pure _ q) (fun _ => by unfold mask; split <;> simp) _

lemma thermal_le_iff (P : Thermal t) (hs : IsScore A s) {b} (hb : 0 ≤ b) :
    P.ρ A (weigh t T s) ≤ b ↔ ∀ n, 0 < n → ∀ q : Sector A n,
      P.ρ (A.pow n) (piece q T) * Real.exp (total s n (sample q)) ≤ b ^ n := by
  refine ⟨fun h n _ q => (thermal_piece_le P hs q T).trans
    (pow_le_pow_left₀ (P.nonneg ..) h n), fun h => ?_⟩
  let B := insert 0 A.finite_supp.toFinset
  have hw : 0 ≤ width B + t := add_nonneg (TensorCost.width_nonneg _) P.tpos.le
  refine Profile.le_of_slow (Keys A) hb hw (fun n => ?_)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [pow_zero, pow_zero, one_mul]
    exact Real.one_le_rpow (by norm_num) (mul_nonneg hw (bits_nonneg _))
  rw [← P.pow, ← sum_piece A, mul_comm (width B + t), Real.rpow_mul (by positivity),
      rpow_bits, mul_comm]
  have hsupp : (A.pow n).supp ⊆ B := (A.supp_pow _).trans (by simp [B])
  exact P.sum_le (Finset.insert_nonempty ..) hsupp
    (fun q => (thermal_piece_weigh P hs T q).le.trans (h n hn q))

lemma thermal_log_le_iff (P : Thermal t) (hs : IsScore A s) (hT : T ≠ 0) {b} :
    P.log A (weigh t T s) ≤ b ↔ ∀ n, 0 < n → ∀ q : Sector A n, piece q T ≠ 0 →
      P.log (A.pow n) (piece q T) + total s n (sample q) ≤ n * b := by
  rw [← Real.exp_le_exp, P.exp_log _ (weigh_eq_zero.not.mpr hT),
    thermal_le_iff P hs (Real.exp_pos _).le]
  refine forall_congr' fun n => forall_congr' fun _ => forall_congr' fun q => ?_
  by_cases h : piece q T = 0
  · rw [h, P.zero, zero_mul]
    exact iff_of_true (by positivity) (by simp)
  · rw [imp_iff_right h]
    conv_rhs => rw [← Real.exp_le_exp, Real.exp_add, P.exp_log _ h, Real.exp_nat_mul]

lemma thermal_mono (P : Thermal t) (hs : IsScore A s) {r} (hr : IsScore A r)
    {c : ℝ} (hT : T ≠ 0) (h : ∀ x, T x ≠ 0 → s x ≤ r x + c) :
    P.log A (weigh t T s) ≤ P.log A (weigh t T r) + c := by
  rw [thermal_log_le_iff P hs hT]
  intro n hn q hq
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hq
  have hb := (thermal_log_le_iff P hr hT).mp le_rfl n hn q hq
  have he : total s n x ≤ total r n x + n * c := by
    simpa [total, Finset.sum_add_distrib] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => h _ (piece_ne hx i))
  rw [total_piece hs hx, total_piece hr hx] at he
  linear_combination he + hb

/-! ### Archimedean comparison -/

variable {P : Thermal t} {v : Profile} {σ : ℂ ≃ₐ[ℚ] ℂ}

omit [Nonempty X] in
lemma eu_piece_le (q : Sector L n) (T : X → ℂ) :
    eu (piece q T) ≤ eu T ^ n := by
  rw [← eu_tpow]
  apply eu_mono
  intro x
  rw [piece, Pi.mul_apply, mask]
  split
  · rw [mul_one]
  · rw [mul_zero, norm_zero]
    exact norm_nonneg _

lemma thermal_upper_rate (hp : ProfileBound P v σ ⊤) (hs : IsScore A s) (T : X → ℂ) :
    P.ρ A (weigh t (σ ∘ T) s) ≤ rate v A T s * eu (σ ∘ T) ^ t := by
  rw [thermal_le_iff P hs (mul_nonneg (rate_nonneg ..) (Real.rpow_nonneg (eu_nonneg _) _))]
  intro n _ q
  rw [← piece_map]
  apply (mul_le_mul_of_nonneg_right (hp.upper _ (fun _ => trivial)) (Real.exp_pos _).le).trans
  rw [mul_right_comm, mul_pow, piece_map, Real.rpow_pow_comm (eu_nonneg _)]
  exact mul_le_mul (piece_le v hs q T)
    (Real.rpow_le_rpow (eu_nonneg _) (eu_piece_le ..) P.tpos.le)
    (Real.rpow_nonneg (eu_nonneg _) _) (pow_nonneg (rate_nonneg ..) n)

theorem thermal_upper (hp : ProfileBound P v σ ⊤) (hs : IsScore A s) (T : X → ℂ) :
    P.log A (weigh t (σ ∘ T) s) ≤ fee v A T s + t * Real.log (eu (σ ∘ T)) := by
  by_cases hT : T = 0
  · subst T
    have h : σ ∘ (0 : X → ℂ) = 0 := by ext; simp
    rw [h, weigh_eq_zero.mpr rfl, Thermal.log, P.zero]
    simp [eu]
  have hn := Places.conjugated_ne σ hT
  rw [← Real.exp_le_exp, Real.exp_add, exp_fee _ _ _ hT,
    P.exp_log _ (weigh_eq_zero.not.mpr hn), mul_comm t, Real.exp_mul, Real.exp_log (eu_pos hn)]
  exact thermal_upper_rate hp hs T

/-! ### JointMean comparison -/

open Places

lemma light_thermal (hs : IsScore A s) (T : X → ℂ) :
    SampleLogBounded (fun a : Sample v t => a.P.log A (weigh t (a.σ ∘ T) s)) := by
  obtain ⟨x,hx⟩ := Finite.exists_min s
  let c := min 0 (s x)
  refine LogBoundedOn.sandwich
    ((SampleLogBounded.price A T).add (SampleLogBounded.const c))
    ((SampleLogBounded.const (fee v A T s)).add ((SampleLogBounded.eu T).const_mul t))
    (fun a => ?_) (fun a => thermal_upper a.friendly hs T)
  by_cases hz : a.σ ∘ T = 0
  · rw [hz, weigh_eq_zero.mpr rfl]
    exact add_le_of_nonpos_right (min_le_left ..)
  have hm := thermal_mono a.P (IsScore.zero A) hs (c := -c) hz
    (fun y _ => sub_nonneg.mpr ((min_le_right ..).trans (hx y)))
  rw [weigh_plain] at hm
  exact le_sub_iff_add_le.mp hm

omit [Nonempty X] in
lemma lmax_piece (w : Place) {q : Sector L n} (hq : piece q T ≠ 0) :
    w.lmax (piece q T) ≤ n * w.lmax T := by
  apply w.lmax_le hq
  intro x
  rw [piece, Pi.mul_apply, mask, Real.exp_nat_mul]
  split
  · rw [mul_one, tpow_apply, map_prod]
    simpa using Finset.prod_le_prod₀
      (s := Finset.univ) (fun _ _ => w.abv.nonneg _)
      (fun i _ => w.le_exp_lmax T (x i))
  · rw [mul_zero, map_zero]
    positivity

lemma fee_le_of_sector (hs : IsScore L s) (hT : T ≠ 0) {b}
    (h : ∀ n, 0 < n → ∀ q : Sector L n, piece q T ≠ 0 →
      ice v (A.pow n) (piece q T) + total s n (sample q) ≤ n * b) :
    fee v A T s ≤ b := by
  rw [← Real.exp_le_exp, exp_fee _ _ _ hT]
  refine rate_le_of_sector hs (Real.exp_pos _).le ?_
  intro n hn q
  by_cases hq : piece q T = 0
  · rw [hq, v.zero, zero_mul]
    positivity
  have hp := zero_lt_one.trans_le (v.one_le (A.pow n) hq)
  rw [← Real.exp_log hp, ← Real.exp_add, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (h n hn q hq)

variable {μ : Law} (B : JointMean μ v t)

theorem bath_bridge (hs : IsScore A s) (hT : T ≠ 0)
    {A' : Layout Plane X} {r : ℝ} (hm : Move t A A' r) :
    2 * fee v A' T s - fee v A T s + r ≤
      B.arch (fun a => a.P.log A (weigh t (a.σ ∘ T) s))
        + t * μ.fin (fun w => (Place.fin w).lmax T) := by
  rw [← le_sub_iff_add_le, sub_le_iff_le_add, mul_comm 2,
    ← le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  apply fee_le_of_sector hs hT
  intro n hn q hq
  have h := B.bridge (hm.pow n) _ hq
  have hc := (fee_le_iff_sector (v := v) hs hT).mp le_rfl n hn q hq
  have ha := B.mono
    ((SampleLogBounded.price (A.pow n) (piece q T)).add (SampleLogBounded.const (total s n (sample q))))
    ((light_thermal hs T).const_mul n)
    (fun a => by
      rw [piece_map]
      exact (thermal_log_le_iff a.P hs (conjugated_ne _ hT)).mp le_rfl n hn q
        (by rw [← piece_map]; exact conjugated_ne _ hq))
  have hf := μ.fin_mono (LogBoundedOn.lmax (piece q T)) ((LogBoundedOn.lmax T).const_mul n)
    (fun _ => lmax_piece _ hq)
  rw [mean_add, B.const, mean_const_mul] at ha
  rw [mean_const_mul] at hf
  have ht := B.tpos
  unfold ice at h ⊢
  linear_combination (h + hc + ha + t * hf) / 2

theorem bath_lower (hs : IsScore A s) (hT : T ≠ 0) :
    fee v A T s ≤
      B.arch (fun a => a.P.log A (weigh t (a.σ ∘ T) s))
        + t * μ.fin (fun w => (Place.fin w).lmax T) := by
  linarith only [bath_bridge B hs hT (Move.refl t A)]

/-- Quantitative cold limit; uniform in scores, positions and profile. -/
theorem bath_abs (hs : IsScore A s) (hT : T ≠ 0) :
    B.arch (fun a => |a.P.log A (weigh t (a.σ ∘ T) s) - fee v A T s|) ≤
      t * (μ.fin (fun w => (Place.fin w).lmax T) +
        2 * μ.arch (fun σ => |Real.log (eu (σ ∘ T))|)) := by
  have h := (light_thermal (v := v) (t := t) hs T).sub (SampleLogBounded.const (fee v A T s))
  apply le_trans (B.mono h.abs
    (h.neg.add ((SampleLogBounded.eu T).abs.const_mul (2 * t)))
    (fun a => by
      have h0 := thermal_upper a.friendly hs T
      have h1 := mul_le_mul_of_nonneg_left
        (le_abs_self (Real.log (eu (a.σ ∘ T)))) B.tpos.le
      have h2 := mul_nonneg B.tpos.le (abs_nonneg (Real.log (eu (a.σ ∘ T))))
      exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h0, h1]⟩))
  rw [mean_add, mean_neg, mean_sub, B.const, mean_const_mul,
    B.project (fun σ => |Real.log (eu (σ ∘ T))|)]
  linear_combination bath_lower B hs hT

end OAI.NumberTheory.Transcendence.PeriodRelations.Score
