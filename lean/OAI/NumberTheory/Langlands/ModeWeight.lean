module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Laws
public import OAI.NumberTheory.Langlands.UDual.CompactCasimir
public import OAI.NumberTheory.Langlands.Comp
public import OAI.NumberTheory.Langlands.TimeMode.Mode
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.AngularMass
import OAI.NumberTheory.Langlands.UDual.CasimirCount
import OAI.NumberTheory.Langlands.UnitDecay
import Mathlib.Analysis.PSeries

/-!
# Summable majorants on modes

Combine Casimir counting and angular mass. We use separation of variables
instead of joint dyadic shells.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsCompactLie G]

variable (G) in
public theorem UDual.exists_summable_casimir : ∃ m : ℕ,
    Summable (fun ρ : UDual G ↦ (ρ.dim : ℝ)^2 / (1 + ρ.casimir)^m) := by
  obtain ⟨C, hC, bd⟩ := casimir_count G
  let d := Module.finrank ℝ (LieAlg G)
  let f (n : ℕ) := 1 / (n+1 : ℝ)^2
  have hf : Summable f := by
    have h := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide))
    simpa [f] using h
  have hc := (hf.mul_left C)
  let shell (ρ : UDual G) := ⌊ρ.casimir⌋₊
  refine ⟨d+2, summable_of_sum_le (c := ∑' n, C*f n)
    (fun ρ ↦ div_nonneg (sq_nonneg _) (pow_nonneg (add_nonneg zero_le_one ρ.casimir_nonneg) _))
    (fun s ↦ ?_)⟩
  rw [← Finset.sum_fiberwise_of_maps_to
      (fun i hi ↦ Finset.mem_image_of_mem (s := s) shell hi)]
  refine le_trans ?_ (hc.sum_le_tsum (s.image shell) fun n _ ↦ by unfold f; positivity)
  refine Finset.sum_le_sum fun n _ ↦ ?_
  have h1 : 1 ≤ (n:ℝ)+1 := by simp
  calc
    _ ≤ (∑ ρ ∈ s with shell ρ = n, (ρ.dim : ℝ)^2) / ((n:ℝ)+1)^(d+2) := by
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun ρ hρ ↦ ?_
      have he := (Finset.mem_filter.mp hρ).2
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      rw [← he, add_comm]
      exact add_le_add le_rfl (Nat.floor_le ρ.casimir_nonneg)
    _ ≤ (C * ((n:ℝ)+1)^d) / ((n:ℝ)+1)^(d+2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      refine bd _ h1 _ fun ρ hρ ↦ ?_
      refine le_trans ?_ (show (n:ℝ)+1 ≤ _ by nlinarith only [h1])
      rw [← (Finset.mem_filter.mp hρ).2]
      exact (Nat.lt_floor_add_one _).le
    _ = C * f n := by
      rw [pow_add, ← div_div, mul_div_cancel_right₀ _ (by positivity)]
      simp [f, div_eq_mul_inv]

namespace FundamentalCurve.Wave

private def wt (t : ℝ) := (1+|t|)^(-(2:ℝ))

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [MeasurableSpace K] [Wave K] [Laws K]

private lemma sum_time (π : K →ₜ* G) (hs : Function.Surjective π) :
    ∃ B : ℝ, ∀ ρ : UDual G,
      Summable (fun t ↦ (freq (ρ.comp π hs)).real {t} * wt t) ∧
      ∑' t, (freq (ρ.comp π hs)).real {t} * wt t ≤ B * ρ.dim * (1 + ρ.casimir) := by
  obtain ⟨C, hC, bd⟩ := angular_mass_proj π hs
  obtain ⟨D, hD, hb⟩ := integral_bound_neg_rpow_log (show 1 < (2:ℝ) by norm_num)
  refine ⟨2*D*C, fun ρ ↦ ?_⟩
  let μ := freq (ρ.comp π hs)
  have : IsLocallyFiniteMeasure μ := (Laws.spectral.bound _).growth.isLocallyFiniteMeasure
  have hx : ρ.casimir ≥ 0 := ρ.casimir_nonneg
  obtain ⟨hi, hu⟩ := hb μ (1 + ρ.casimir) (C * ρ.dim) (by positivity) (by positivity)
    (fun t ↦ by
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal (bd ρ t))
      exact (ENNReal.ofReal_toReal isCompact_Icc.measure_lt_top.ne).symm.le) 0
  simp only [sub_zero, abs_zero, add_zero] at hi hu
  have hf (s : Finset ℝ) :
      (∑ t ∈ s, μ.real {t} * wt t) ≤ 2*D*C * ρ.dim * (1 + ρ.casimir) := by
    refine (setIntegral_finset s hi.integrableOn).symm.le.trans ?_
    refine (setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ ↦ by positivity)).trans
      (hu.trans ?_)
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    refine (mul_le_mul_of_nonneg_left (show 1 + ρ.casimir + Real.log 2 ≤
      2 * (1 + ρ.casimir) by linarith only [hl,hx]) (by positivity)).trans_eq ?_
    ring
  have hh := summable_of_sum_le (fun t ↦ mul_nonneg measureReal_nonneg
    (show 0 ≤ wt t by unfold wt; positivity)) hf
  exact ⟨hh, hh.tsum_le_of_sum_le hf⟩

private lemma wt_lower {x d : ℝ} (hx : 0 < x) (hd : 0 ≤ d) (hx1 : 1 ≤ x)
    (t : ℝ) (k : ℕ) :
    d ≤ (2*d / x^k * wt t) * (x + t^2)^(k+1) := by
  have hl : (1+|t|)^2 ≤ 2*(x+t^2) := by
    nlinarith only [hx1, sq_abs t, sq_nonneg (1-|t|)]
  rw [wt, Real.rpow_neg (by positivity), Real.rpow_two, ← div_eq_mul_inv,
    div_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity), pow_succ _ k]
  calc
    _ ≤ d * ((x+t^2)^k * (2*(x+t^2))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hx.le
        (le_add_of_nonneg_right (sq_nonneg t)) _) hl (by positivity) (by positivity)) hd
    _ = _ := by ring

private lemma aux {x : ℝ} (hx : 0 < x) (B d : ℝ) (k : ℕ) :
    2*d / x^(k+1) * (B*d*x) = 2*B * (d^2 / x^k) := by
  rw [pow_succ]
  field_simp

private lemma prod_sum {α β : Type*} {v : α → ℝ} (hv : ∀ a, 0 ≤ v a) (f : α → β → ℝ)
    (hp : ∀ a t, 0 ≤ f a t) {c : α → ℝ}
    (hb : ∀ a, Summable (f a) ∧ ∑' t, f a t ≤ c a)
    (h : Summable (fun a ↦ v a * c a)) :
    Summable (fun p : α × β ↦ v p.1 * f p.1 p.2) := by
  have hp' a t : 0 ≤ v a * f a t := mul_nonneg (hv a) (hp _ _)
  refine (summable_prod_of_nonneg (f := fun p ↦ v p.1 * f p.1 p.2)
    (fun p ↦ hp' p.1 p.2)).mpr
    ⟨fun a ↦ (hb a).1.mul_left (v a), ?_⟩
  refine h.of_nonneg_of_le (g := fun a ↦ ∑' t, v a * f a t)
    (fun a ↦ tsum_nonneg (hp' a)) (fun a ↦ ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (hb a).2 (hv a)

public theorem exists_mode_weight (π : K →ₜ* G) (hs : Function.Surjective π)
    (m : TimeMode K → ℕ) (hm : ∀ p : TimeMode K, freq p.1 {p.2} = m p) :
    ∃ (n : ℕ) (w : TimeMode K → ℝ), (∀ p, 0 ≤ w p) ∧
      Summable (fun i : (p : TimeMode K) × Fin (m p) ↦ w i.1) ∧
      ∀ (ρ : UDual G) (t : ℝ),
        ρ.dim ≤ w ⟨ρ.comp π hs, t⟩ * (1 + ρ.casimir + t^2)^n := by
  obtain ⟨k, hk⟩ := UDual.exists_summable_casimir G
  obtain ⟨B, hb⟩ := sum_time π hs
  let i (p : UDual G × ℝ) : TimeMode K := ⟨p.1.comp π hs, p.2⟩
  have hi : Function.Injective i := fun _ _ h ↦ Prod.ext
    (UDual.comp_injective π hs (congrArg (fun p : TimeMode K ↦ p.1) h))
    (congrArg (fun p : TimeMode K ↦ p.2) h)
  let v (ρ : UDual G) := 2 * (ρ.dim : ℝ) / (1 + ρ.casimir)^(k+1)
  let w := Function.extend i (fun p ↦ v p.1 * wt p.2) 0
  have hx (ρ : UDual G) : 1 ≤ 1 + ρ.casimir := le_add_of_nonneg_right ρ.casimir_nonneg
  have hx' (ρ) := zero_lt_one.trans_le (hx ρ)
  have vp (ρ) : 0 ≤ v ρ := div_nonneg (by positivity) (pow_nonneg (hx' _).le _)
  have we p : w (i p) = v p.1 * wt p.2 := hi.extend_apply ..
  have wz p (h : p ∉ range i) : w p = 0 := Function.extend_apply' _ _ _ h
  have wp p : 0 ≤ w p := by
    by_cases h : p ∈ range i
    · obtain ⟨_,rfl⟩ := h
      rw [we]
      exact mul_nonneg (vp _) (by unfold wt; positivity)
    · exact (wz p h).ge
  refine ⟨k+1+1, w, wp, ?_, fun ρ t ↦ ?_⟩
  case refine_2 =>
    rw [show w ⟨_,_⟩ = _ from we (ρ,t)]
    exact wt_lower (hx' _) (Nat.cast_nonneg _) (hx _) _ _
  refine (summable_sigma_of_nonneg fun j ↦ wp j.1).mpr ⟨fun p ↦ (hasSum_fintype _).summable, ?_⟩
  simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply (hi.summable_iff (fun p h ↦ by rw [wz p h, mul_zero])).mp
  have me (p : TimeMode K) : (freq p.1).real {p.2} = m p := by simp [measureReal_def, hm p]
  have he : ((fun p ↦ m p * w p) ∘ i) =
      fun p ↦ v p.1 * ((freq (p.1.comp π hs)).real {p.2} * wt p.2) := by
    funext p
    rw [Function.comp_apply, we, ← me, mul_left_comm]
  rw [he]
  refine prod_sum vp (fun ρ t ↦ (freq (ρ.comp π hs)).real {t} * wt t)
    (c := fun ρ ↦ B * ρ.dim * (1 + ρ.casimir))
    (fun ρ t ↦ mul_nonneg measureReal_nonneg
    (show 0 ≤ wt t by unfold wt; positivity)) hb ?_
  exact (hk.mul_left (2*B)).congr fun ρ ↦ (aux (hx' _) _ _ _).symm

end FundamentalCurve.Wave
end OAI.NumberTheory.Langlands
