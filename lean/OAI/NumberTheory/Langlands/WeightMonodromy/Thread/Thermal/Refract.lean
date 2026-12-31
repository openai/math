module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Homogeneity
public import OAI.NumberTheory.Langlands.Tensor.Dilate
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Scenario
import OAI.NumberTheory.Langlands.Bose.Placements

/-! # Scaling raw presentations -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

open Bose Tensor Filter Topology Matrix Kronecker Classical
open scoped Ac

variable {K : Type} [Field K] {T : Thermal K} {A B D E : Row Wires}

def Raw.ray (x : T.Raw A) (c : ℝ) : T.Raw A where
  dn i t := (x.dn i t).dilate c
  up i t := (x.up i t).dilate c

theorem Raw.Anchored.ray {x : T.Raw A} (ax : x.Anchored) (c : ℝ) :
    (x.ray c).Anchored := by
  obtain ⟨s,h⟩ := ax
  refine ⟨s.image (c • ·), h.mono fun i hi t => ?_⟩
  unfold Raw.ray
  simp only [Sheet.dilate,Sheet.support_scale,Sheet.support_place]
  exact ⟨Finset.image_subset_image (hi t).1, Finset.image_subset_image (hi t).2⟩

theorem anchored_zero : (0 : T.Raw A).Anchored :=
  ⟨{0}, Eventually.of_forall fun _ _ =>
    ⟨Sheet.support_single (by simp),Sheet.support_single (by simp)⟩⟩

@[simp] theorem ray_one (x : T.Raw A) : x.ray 1 = x := by ext <;> simp [Raw.ray]

@[simp] theorem ray_zero (c : ℝ) : (0 : T.Raw A).ray c = 0 := by
  ext
  all_goals
    simp only [Raw.ray, Raw.dn_zero,Raw.up_zero,Sheet.dilate,place_label,smul_zero]
    simp only [label,Sheet.scale_mk]
    congr 1
    apply SFormat.ext
    · intros; rfl
    · intro; exact mul_zero _

variable [SheetAPI] (h : T.Homogeneous) {c : ℝ} (hc : 0 < c) {x y : T.Raw A}
include h hc

theorem price_ray (x y : T.Raw A) (J i u) :
    T.price (x.ray c) (y.ray c) (c*J) i u = c * T.price x y J i u := by
  unfold price Raw.ray connect
  dsimp only
  rw [mul_left_comm i.s c, ← pt_axis_smul, ← Sheet.dilate_translate,
    ← Sheet.dilate_zipWith, (T.law i u).cost_dilate (h.homog i u) hc, mul_assoc c J]
  exact trim_mul _ _ _ hc.le

theorem Q_ray (x y : T.Raw A) (J) :
    T.Q (x.ray c) (y.ray c) (c*J) = T.Q x y J := by
  unfold Q
  simp only [price_ray h hc,EReal.toReal_mul,EReal.toReal_coe,
    mul_div_mul_left _ _ hc.ne']

theorem bounded_ray (b : x.Bounded y) : (x.ray c).Bounded (y.ray c) := by
  intro J hJ
  obtain ⟨C,hC⟩ := b _ (div_pos hJ hc)
  refine ⟨c*C, hC.mono fun i hi u => ?_⟩
  rw [← mul_div_cancel₀ J hc.ne', price_ray h hc,EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left (hi u) (by simpa using hc.le)

theorem good_ray (hx : x.Good) (ax : x.Anchored) : (x.ray c).Good where
  supported := (ax.ray c).supported
  partner J hJ ε hε := by
    filter_upwards [hx.partner _ (div_pos hJ hc) _ (div_pos hε hc)] with i hi u
    rw [← mul_div_cancel₀ J hc.ne', price_ray h hc, ← mul_div_cancel₀ ε hc.ne',
      ← mul_neg,EReal.coe_mul,EReal.coe_mul]
    have h0 : (0:EReal) ≤ c := by simpa using hc.le
    exact ⟨mul_le_mul_of_nonneg_left (hi u).1 h0,mul_le_mul_of_nonneg_left (hi u).2 h0⟩
  bounded_dn := by simpa using bounded_ray h hc hx.bounded_dn
  bounded_up := by simpa using bounded_ray h hc hx.bounded_up

variable (M : Model T) (hx : x.Good) (ax : x.Anchored)
include hx ax

theorem eq_ray (hy : y.Good) (ay : y.Anchored) :
    rk (M.pt (x.ray c)) - rk (M.pt (y.ray c)) = c * (rk (M.pt x) - rk (M.pt y)) ∧
    dist (M.pt (x.ray c)) (M.pt (y.ray c)) = c * dist (M.pt x) (M.pt y) := by
  rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg hc.le dist_nonneg)]
  apply M.identify (good_ray h hc hx ax) (good_ray h hc hy ay)
  rw [mul_pow,mul_div_assoc]
  have ht : Tendsto (fun J => J/c) atTop atTop := tendsto_id.atTop_div_const hc
  refine (((M.expansion hx hy).comp ht).const_mul _).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with J hJ
  simp only [Function.comp_apply]
  rw [← Q_ray h hc x y,mul_div_cancel₀ _ hc.ne']
  field_simp

theorem radial [ThreadAPI] :
    rk (M.pt (x.ray c)) = c * rk (M.pt x) ∧
    dist (M.pt (x.ray c)) 0 = c * dist (M.pt x) 0 := by
  simpa using eq_ray h hc M hx ax Raw.good_zero anchored_zero

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal
