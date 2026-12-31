module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Band.Tariff.Price

import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Covering.OneDim

/-! Cost is integral of the price. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Band.Tariff

open _root_.MeasureTheory Filter Set Topology IsUnifLocDoublingMeasure

private def before (P : Scalar) (x) := mask P (measurableSet_Iic (a := x))
private def slice (P : Scalar) (x y) := mask P (measurableSet_Ioc (a := x) (b := y))
private def slice₀ (P : Scalar) (x r) := (bar r (τ P x)).right (atTime x)

private lemma slice₀_eq (P : Scalar) (x r) :
    τ (slice₀ P x r) = (Ioc x (x+r)).indicator (fun _ => τ P x) := by
  ext a
  rw [slice₀, τ_right, τ_bar, max_eq_left (τ_nn ..)]
  have e : a-x ∈ Ioc 0 r ↔ a ∈ Ioc x (x+r) := by
    simp only [mem_Ioc, sub_pos, sub_le_iff_le_add']
  simp [indicator, e]

private lemma slice_dist (P : Scalar) (x r) :
    dist (slice P x (x+r)) (slice₀ P x r) = ∫ a in Icc x (x+r), ‖τ P a - τ P x‖ := by
  rw [dist_real, slice, τ_mask, slice₀_eq,
    integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Ioc]
  congr 1
  ext a
  by_cases ha : a ∈ Ioc x (x+r) <;> simp [ha]

private lemma shift_micro (x : ℝ) : Tendsto (fun r => x+r) micro (𝓝[>] x) :=
  tendsto_nhdsWithin_iff.mpr
    ⟨by
      simpa using (tendsto_id.mono_left (micro_le.trans nhdsWithin_le_nhds)).const_add x,
     micro_pos.mono (fun _ h => lt_add_of_pos_right x h)⟩

private lemma error_lim (P : Scalar) :
    ∀ᵐ x : ℝ, Tendsto (fun r => dist (slice P x (x+r)) (slice₀ P x r) / r) micro (𝓝 0) := by
  filter_upwards [(vitaliFamily volume 1).ae_tendsto_average_norm_sub
    (τ_int P).locallyIntegrable] with x hx
  refine (hx.comp (x.tendsto_Icc_vitaliFamily_right.comp (shift_micro x))).congr' ?_
  filter_upwards [micro_pos] with r hr
  simp [average, slice_dist, hr.le, div_eq_inv_mul]

variable {L : Scalar → Scalar → ℝ → ℝ} (P Q : Scalar)

private def primitive (L : Scalar → Scalar → ℝ → ℝ) (P Q : Scalar) (d x : ℝ) :=
  L (before P x) (before Q x) d

variable (h : Tariff L) {d : ℝ} (hd : 0 ≤ d)
include h hd

private lemma diff {x y} (hxy : x ≤ y) :
    primitive L P Q d y - primitive L P Q d x = L (slice P x y) (slice Q x y) d := by
  let s := measurableSet_Iic (a := x)
  have e (A : Scalar) : mask (before A y) s = before A x := by
    apply τ_ext
    rw [τ_mask, before, before, τ_mask, τ_mask, indicator_indicator,
      inter_eq_left.mpr (Iic_subset_Iic.mpr hxy)]
    intro; rfl
  have f (A : Scalar) : mask (before A y) s.compl = slice A x y := by
    apply τ_ext
    rw [τ_mask, before, τ_mask, slice, τ_mask, indicator_indicator, compl_Iic,
      Ioi_inter_Iic]
    intro; rfl
  rw [primitive, primitive, h.split _ _ s hd, e, e, f, f, add_sub_cancel_left]

private lemma mono_prim : Monotone (primitive L P Q d) := by
  intro x y hxy
  rw [← sub_nonneg, h.diff P Q hd hxy]
  exact h.nn _ _ hd

private lemma ac_prim (a b) : AbsolutelyContinuousOnInterval (primitive L P Q d) a b := by
  obtain ⟨C, hC⟩ := P.bdd
  suffices hLip : LipschitzWith (d*C).toNNReal (primitive L P Q d) from
    hLip.lipschitzOnWith.absolutelyContinuousOnInterval
  apply LipschitzWith.of_dist_le_mul
  intro x y
  wlog hxy : y ≤ x generalizing x y
  · rw [dist_comm, dist_comm x]
    exact this _ _ (le_of_not_ge hxy)
  rw [Real.coe_toNNReal']
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left (d*C) 0)
    dist_nonneg)
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (h.mono_prim P Q hd hxy)),
    h.diff P Q hd hxy, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy), mul_assoc]
  refine (h.ub _ _ hd).trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans ?_) hd)
  rw [slice, mass_mask]
  calc
    _ ≤ ∫ _ in Ioc y x, C := by
      apply integral_mono (τ_int P).integrableOn (integrable_const _)
      exact fun a => (le_abs_self (τ P a)).trans (hC _)
    _ = _ := by
      rw [setIntegral_const, Real.volume_real_Ioc, max_eq_left (sub_nonneg.mpr hxy),
          smul_eq_mul, mul_comm]

private lemma slice₀_lim (x) :
    Tendsto (fun r => L (slice₀ P x r) (slice₀ Q x r) d / r)
      micro (𝓝 (fee (price L) P Q 0 d x)) := by
  rw [fee, add_zero]
  refine ((h.rate_lim (τ P x) (τ Q x) (mul_nonneg hd (Real.exp_pos (-x)).le)).const_mul
    (Real.exp x)).congr (fun r => ?_)
  rw [rate, slice₀, slice₀, h.shift _ _ _ hd, mul_div_assoc]

private lemma slice_lim :
    ∀ᵐ x, Tendsto (fun r => L (slice P x (x+r)) (slice Q x (x+r)) d / r)
      micro (𝓝 (fee (price L) P Q 0 d x)) := by
  filter_upwards [error_lim P, error_lim Q] with x hp hq
  apply (h.slice₀_lim P Q hd x).congr_dist
  have hh := (hp.add hq).const_mul d
  rw [add_zero, mul_zero] at hh
  refine squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) ?_ hh
  filter_upwards [micro_pos] with r hr
  rw [dist_comm, Real.dist_eq, ← sub_div, abs_div, abs_of_pos hr,
    ← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (h.lip _ _ _ _ hd) hr.le

private lemma derivative :
    deriv (primitive L P Q d) =ᵐ[volume] fee (price L) P Q 0 d := by
  filter_upwards [(h.mono_prim P Q hd).ae_differentiableAt, h.slice_lim P Q hd] with x hx ht
  apply tendsto_nhds_unique _ ht
  refine (hx.hasDerivAt.tendsto_slope.comp
    ((shift_micro x).mono_right (nhdsGT_le_nhdsNE _))).congr' ?_
  filter_upwards [micro_pos] with r hr
  rw [Function.comp_apply, slope_fun_def_field]
  dsimp only
  rw [h.diff P Q hd (le_add_of_nonneg_right hr.le), add_sub_cancel_left]

public lemma integral_price : L P Q d = ∫ x, fee (price L) P Q 0 d x := by
  obtain ⟨r, hr, hs⟩ := ((τ_cpt P).union (τ_cpt Q)).isBounded.subset_ball_lt 0 0
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hs
  have hp := ((subset_tsupport (τ P)).trans subset_union_left).trans
    (hs.trans Ioo_subset_Ioc_self)
  have hq := ((subset_tsupport (τ Q)).trans subset_union_right).trans
    (hs.trans Ioo_subset_Ioc_self)
  have e (A : Scalar) (ha : Function.support (τ A) ⊆ Ioc (-r) r) :
      slice A (-r) r = A := by
    apply τ_ext
    rw [slice, τ_mask, indicator_eq_self.2 ha]
    intro; rfl
  have ha : -r ≤ r := (neg_nonpos.mpr hr.le).trans hr.le
  have ft := (h.ac_prim P Q hd (-r) r).integral_deriv_eq_sub
  rw [h.diff P Q hd ha, e _ hp, e _ hq, intervalIntegral.integral_of_le ha,
      integral_congr_ae (ae_restrict_of_ae (h.derivative P Q hd))] at ft
  rw [← ft]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hx' : τ P x = 0 := not_ne_iff.mp (mt (@hp x) hx)
  rw [fee, add_zero, (h.price_ramp (τ_nn P x) (τ_nn Q x)).zero
    (by rw [hx', zero_mul]) _ (mul_nonneg hd (Real.exp_pos _).le), mul_zero]

end OAI.NumberTheory.Langlands.FundamentalCurve.Band.Tariff
