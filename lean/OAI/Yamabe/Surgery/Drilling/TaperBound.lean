module

public import OAI.Yamabe.Surgery.Drilling.TaperCompare
public import OAI.Yamabe.Surgery.Drilling.TaperProfileIdentities
import OAI.Yamabe.Surgery.Drilling.TaperCigarProfile

namespace OAI

/-!
# From germ comparisons to weighted bounds

This file is independent of the definition of scalar curvature. It packages
exactly which properties of scalar curvature are used; the differential
geometry input later amounts to instantiating `Scalars`.
-/

set_option autoImplicit false

noncomputable section
namespace Yamabe.Surgery.Drilling.Taper

open Yamabe.TorusCap Profiles Set Real Filter Topology

local notation "Ambient" => ℂ × CoreTorus

public theorem compact_radius (r : ℝ) :
    IsCompact {w : Ambient | ‖w.1‖ ≤ r} := by
  have he : {w : Ambient | ‖w.1‖ ≤ r} = Metric.closedBall 0 r ×ˢ univ := by
    ext; simp
  rw [he]
  exact (isCompact_closedBall ..).prod isCompact_univ

public structure Scalars (S : ℝ → ℝ → (Ambient) → ℝ) : Prop where
  continuous {R} (hR : 1 ≤ R) : Continuous (Function.uncurry (S R))
  congr {t t'} (h : solder 1 t = solder 1 t') : S 1 t = S 1 t'
  cigar (w : Ambient) (hw : ‖w.1‖ ≤ 1) : 0 ≤ S 1 1 w
  scale {R t t' z d : ℝ} {g : ℝ → ℝ} {w : Ambient}
    (hR : 1 ≤ R) (hw : 0 < ‖w.1‖) (h : Comparison R t ‖w.1‖ t' z d g) :
    ∃ v : Ambient, ‖v.1‖ = g ‖w.1‖ ∧ z^2 * S R t w = S 1 t' v

public theorem comparison_profiles {R t r t' z d : ℝ} {g : ℝ → ℝ}
    (h : Comparison R t r t' z d g) :
    ∀ᶠ x in 𝓝 r,
      (profile R t x).vol = z * ((profile 1 t' (g x)).vol * deriv g x) ∧
      (profile R t x).mer = (profile 1 t' (g x)).mer ∧
      (profile R t x).frame = d • (profile 1 t' (g x)).frame := by
  filter_upwards [h.near] with x hx
  obtain ⟨ha,hs,hb,he⟩ := hx
  simp only [profile_def]
  refine ⟨ha, ?_, ?_⟩
  · rw [← hb]
    rcases he with he|⟨hb',hx,hgx⟩
    · rw [← he]
    · have hp := CigarProfile.profile_spec .old
      rw [hb', hp.large hx, hp.large hgx, sub_self, zero_mul, zero_mul]
  · rw [Profiles.frame, Profiles.frame, hs, hb, mul_smul]

public theorem det_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ R t, ∀ r ∈ Icc (0:ℝ) 10,
      (profile R t r).det r ≤ C * weight R t r := by
  obtain ⟨A,hA,ha⟩ := mer_bounds
  obtain ⟨B,hB,hb⟩ := frame_det_upper
  let D := max A 1
  have hD : 0 < D := one_pos.trans_le (le_max_right ..)
  refine ⟨D * B / 2, by positivity, ?_⟩
  intro R t r hr
  let p := profile R t r
  have hax : 1 ≤ axial R t r := (axial_mem ..).1

  have h0 : p.d0 r ∈ Icc 0 (axial R t r) := by
    rw [DiskBundle.Radial.d0]
    split
    · exact ⟨zero_le_one,hax⟩
    · rw [show p = _ from profile_def R t r]
      exact ⟨zero_le_one.trans hax,le_rfl⟩
  have h1 : p.d1 r ≤ D := by
    rw [DiskBundle.Radial.d1]
    split
    · exact le_max_right ..
    · rename_i hn
      have hr0 := lt_of_le_of_ne hr.1 (Ne.symm hn)
      apply le_trans _ (le_max_left A 1)
      refine (div_le_iff₀ (by positivity)).mpr ((ha R t r hr).2.trans ?_)
      exact mul_le_mul_of_nonneg_left
        (le_mul_of_one_le_left hr.1 (by linarith [two_le_pi])) hA.le
  have hf : p.frame.det ≤ B * torusScale R t r ^ 2 := by
    rw [show p = _ from profile_def R t r]
    exact hb ..
  have h01 : p.d0 r * p.d1 r ≤ axial R t r * D :=
    (mul_le_mul_of_nonneg_left h1 h0.1).trans (mul_le_mul_of_nonneg_right h0.2 hD.le)
  have hax0 : 0 ≤ axial R t r := zero_le_one.trans hax
  calc
    (profile R t r).det r ≤ axial R t r * D * (B * torusScale R t r ^ 2) / 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul h01 hf (det_pos ..).le (by positivity)) (by norm_num)
    _ = _ := by unfold weight; ring

public theorem det_bound_start :
    ∃ C : ℝ, 0 < C ∧ ∀ R, ∀ r ∈ Icc (0:ℝ) 10,
      (profile R 0 r).det r ≤ C * exp (-2*R) := by
  obtain ⟨C,hC,h⟩ := det_bound
  refine ⟨C,hC,fun R r hr ↦ ?_⟩
  obtain ⟨_,h₂,h₃⟩ := phases_zero (t:=0) le_rfl
  rw [show -2*R = -R + -R by ring, exp_add, ← sq]
  simpa [weight, axial, torusScale, h₂, h₃] using h R 0 r hr

namespace Scalars

variable {S : ℝ → ℝ → (Ambient) → ℝ}

private theorem compact_bound (h : Scalars S) :
    ∃ M : ℝ, 0 < M ∧ ∀ t, ∀ w : Ambient,
      ‖w.1‖ ≤ 10 → (S 1 t w)^2 ≤ M := by
  have hc : Continuous (fun p : ℝ × (Ambient) ↦ (S 1 p.1 p.2)^2) :=
    (h.continuous le_rfl).pow 2
  obtain ⟨M,hM⟩ := (((isCompact_Icc (a:=0) (b:=1)).prod
    (compact_radius 10)).image hc).bddAbove
  refine ⟨max 1 M, one_pos.trans_le (le_max_left ..), fun t w hw ↦ ?_⟩
  have hmem : ∃ t' ∈ Icc (0:ℝ) 1, solder 1 t = solder 1 t' := by
    rcases le_total t 0 with ht|ht
    · refine ⟨0,left_mem_Icc.mpr zero_le_one, ?_⟩
      funext v
      rw [solder_start le_rfl (Or.inl ht), solder_start le_rfl (Or.inl le_rfl)]
    rcases le_total 1 t with ht'|ht'
    · exact ⟨1,right_mem_Icc.mpr zero_le_one, solder_freeze 1 ht'⟩
    exact ⟨t,⟨ht,ht'⟩,rfl⟩
  obtain ⟨t',ht',he⟩ := hmem
  rw [h.congr he]
  exact le_trans (hM ⟨(t',w), ⟨ht',hw⟩, rfl⟩) (le_max_right ..)

private theorem weighted_punctured (h : Scalars S) :
    ∃ C : ℝ, 0 < C ∧ ∀ R, 1 ≤ R → ∀ t, ∀ w : Ambient, ‖w.1‖ ∈ Ioc (0:ℝ) 10 →
      ((S R t w)⁻)^2 * weight R t ‖w.1‖ ≤ C * exp (-2*R) := by
  obtain ⟨M,hM,hb⟩ := compact_bound h
  obtain ⟨C,hC,hc⟩ := exists_comparison
  refine ⟨M*C, mul_pos hM hC, ?_⟩
  intro R hR t w hw
  rcases le_or_gt 0 (S R t w) with hp|hn
  · rw [negPart_eq_zero.mpr hp, zero_pow (by decide), zero_mul]
    positivity
  rw [negPart_eq_neg.mpr hn.le, neg_sq]
  obtain ⟨t',z,d,g,hcmp,hor⟩ := hc R hR t _ hw
  obtain ⟨v,hv,he⟩ := h.scale hR hw.1 hcmp
  rcases hor with ⟨rfl,hg⟩|hg
  · have hneg := mul_neg_of_pos_of_neg (sq_pos_of_pos hcmp.scale_pos) hn
    rw [he] at hneg
    exact (hneg.not_ge (h.cigar v (hv.trans_le hg))).elim
  calc
    (S R t w)^2 * weight R t ‖w.1‖ ≤
        (S R t w)^2 * (C * exp (-2*R) * z^4) :=
      mul_le_mul_of_nonneg_left hg (sq_nonneg _)
    _ = (S 1 t' v)^2 * C * exp (-2*R) := by rw [← he]; ring
    _ ≤ _ := by gcongr; exact hb t' v (hv.trans_le hcmp.radius.2)

private theorem weighted (h : Scalars S) :
    ∃ C : ℝ, 0 < C ∧ ∀ R, 1 ≤ R → ∀ t, ∀ w : Ambient, ‖w.1‖ ≤ 10 →
      ((S R t w)⁻)^2 * weight R t ‖w.1‖ ≤ C * exp (-2*R) := by
  obtain ⟨C,hC,hc⟩ := weighted_punctured h
  refine ⟨C,hC,?_⟩
  rintro R hR t ⟨z,θ⟩ hz
  by_cases he : z = 0
  · subst z
    have hw : Continuous (weight R t) :=
      ((axial_smooth R).continuous.comp (continuous_const.prodMk continuous_id)).mul
        (((torusScale_smooth R).continuous.comp (continuous_const.prodMk continuous_id)).pow 2)
    have hs : Continuous (fun z : ℂ ↦ S R t (z,θ)) :=
      (h.continuous hR).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
    have hf : Continuous (fun z : ℂ ↦ ((S R t (z,θ))⁻)^2 * weight R t ‖z‖) :=
      ((hs.neg.max continuous_const).pow 2).mul (hw.comp continuous_norm)
    apply le_of_tendsto (hf.continuousWithinAt (x:=0) (s:={0}ᶜ))
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0:ℂ) (show (0:ℝ)<10 by norm_num))]
      with z hn hz
    exact hc R hR t (z,θ) ⟨norm_pos_iff.mpr hn, by simpa using hz⟩
  · exact hc R hR t (z,θ) ⟨norm_pos_iff.mpr he, hz⟩

public theorem lower (h : Scalars S) :
    ∃ C : ℝ, 0 < C ∧ ∀ R, 1 ≤ R → ∀ t, ∀ w : Ambient,
      ‖w.1‖ ≤ 10 → -C ≤ S R t w := by
  obtain ⟨C,hC,hc⟩ := weighted h
  refine ⟨√C, by positivity, ?_⟩
  intro R hR t w hw
  rw [neg_le]
  apply le_trans (show -S R t w ≤ (S R t w)⁻ from le_max_left ..)
  apply Real.le_sqrt_of_sq_le
  apply le_of_mul_le_mul_right _ (exp_pos (-2*R))
  exact (mul_le_mul_of_nonneg_left (weight_lower hR t _) (sq_nonneg _)).trans (hc R hR t w hw)

public theorem det_cost (h : Scalars S) :
    ∃ C : ℝ, 0 < C ∧ ∀ R, 1 ≤ R → ∀ t, ∀ w : Ambient, ‖w.1‖ ≤ 10 →
      ((S R t w)⁻)^2 * (profile R t ‖w.1‖).det ‖w.1‖ ≤ C * exp (-2*R) := by
  obtain ⟨C,hC,hc⟩ := weighted h
  obtain ⟨D,hD,hd⟩ := det_bound
  refine ⟨D*C, mul_pos hD hC, ?_⟩
  intro R hR t w hw
  apply le_trans (mul_le_mul_of_nonneg_left (hd R t _ ⟨norm_nonneg _,hw⟩) (sq_nonneg _))
  rw [mul_left_comm, mul_assoc D]
  exact mul_le_mul_of_nonneg_left (hc R hR t w hw) hD.le

end Scalars
end Yamabe.Surgery.Drilling.Taper

end

end OAI
