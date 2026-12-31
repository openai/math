module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.RayGear
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.EN.SunLimit
import OAI.NumberTheory.Langlands.EN.Solar
import OAI.NumberTheory.Langlands.EN.Emit

/-! # Sun and zoom inputs -/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open Langlands

open Langlands.EN MT _root_.Filter Langlands.Lab
open scoped Topology

variable {G P : Geo finiteKit} [IsCone G] (S : Solar G P) {X : L}

private lemma contract (x : State G X) {R q : ℝ} (hR : 0 ≤ R)
    (hq : q ∈ Set.Icc (0:ℝ) 1) :
    interp 0 (S (dilate R x)) q = S (dilate (q*R) x) := by
  rw [← S.map_interp_zero, interp_zero_left _ hq.1 hq.2, dilate_dilate _ hq.1 hR]

private lemma bound_raw {D E d R : ℝ} (hR : 0 < R)
    (h : d^2 ≤ 1/2*(1-1/2)*((R*D)^2-E^2)) :
    d ≤ R * Real.sqrt ((D^2-(E/R)^2)/4) := by
  rw [← div_le_iff₀' hR]
  apply Real.le_sqrt_of_sq_le
  rw [div_pow, div_le_iff₀ (by positivity : 0 < R ^ 2)]
  apply h.trans_eq
  field_simp
  ring

private lemma bound (x y : State G X) {R q : ℝ} (hR : 0 < R)
    (hq : q ∈ Set.Icc (0:ℝ) 1) :
    dist (S (dilate (q*R) (interp x y (1/2))))
      (interp 0 (interp (S (dilate R x)) (S (dilate R y)) (1/2)) q)
      ≤ q*R * Real.sqrt ((dist x y ^ 2 - (dist (S (dilate R x)) (S (dilate R y))/R)^2)/4) := by
  rw [← contract S _ hR.le hq]
  apply (dist_interp_interp_le _ _ _ _ hq.1 hq.2).trans
  rw [dist_self, mul_zero, zero_add, mul_assoc q R]
  apply mul_le_mul_of_nonneg_left _ hq.1
  apply bound_raw hR
  apply dist_interp_sq_le_of_le (by norm_num) (by norm_num)
  · apply (S.dist_le ..).trans_eq
    rw [dist_dilate _ _ hR.le, dist_interp_left _ _ (by norm_num) (by norm_num)]
    ring
  · apply (S.dist_le ..).trans_eq
    rw [dist_dilate _ _ hR.le, dist_interp_right _ _ (by norm_num) (by norm_num)]
    ring

private lemma mid (x y : State G X)
    (h : Tendsto (fun t => dist (S (dilate t x)) (S (dilate t y)) / t)
      atTop (𝓝 (dist x y)))
    (d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto
      (fun u : ℝ => interp 0
        (interp (S (dilate (2*(u+d)) x)) (S (dilate (2*(u+d)) y)) (1/2)) (t/u))
      atTop (𝓝 (S (dilate t (coneAdd x y)))) := by
  have hR : Tendsto (fun u => 2*(u+d)) atTop atTop :=
    (tendsto_atTop_add_const_right atTop d tendsto_id).const_mul_atTop (by norm_num)
  have hq : Tendsto (fun u => (t/u)*(2*(u+d))) atTop (𝓝 (t*2)) := by
    have hd : Tendsto (fun u => d/u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    nth_rw 1 [show t*2 = t*2*(1+0) by ring]
    refine ((hd.const_add 1).const_mul (t*2)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with u hu
    field_simp
  rw [coneAdd, dilate_dilate _ ht (by norm_num)]
  apply (((S.continuous X).tendsto _).comp
    (hq.dilate (tendsto_const_nhds (x := interp x y (1/2))))).congr_dist
  have hb := hq.mul ((((h.comp hR).pow 2).const_sub (dist x y ^ 2)).div_const 4).sqrt
  rw [sub_self, zero_div, Real.sqrt_zero, mul_zero] at hb
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hb
  filter_upwards [hR.eventually (eventually_gt_atTop 0), eventually_gt_atTop t] with u hR' hu
  have h0 := ht.trans_lt hu
  exact bound S x y hR' ⟨by positivity, (div_le_one h0).mpr hu.le⟩

public theorem rayGear : RayGear where
  cat x y _ h := comparison_interp x y h.1 h.2
  radial x _ _ _ u v t := interp_interp _ x u.1 u.2 v.1 v.2 t.1 t.2
  stretch x _ h := dist_dilate_zero x h
  sun_contract R _ x _ _ h e := contract R x h e
  sun_mid W _ v hv _ x y hx hy d _ ht :=
    mid (W.sun v) x y (sun_asymptotic hx.ne hy.ne hv) d ht
  zoom_emit Z _ A f x _ _ h e := GeoUL.RepAt.emit
    (Zoom.U.fixedCursor A) (Z.cool_rep x) h f (fun _ => f)
    (Zoom.U.reps_fixed _) (e.filter_mono UFrame.omega_le_atTop)
  zoom_anchor Z X s := by
    apply Z.ul.anchor
    refine tendsto_const_nhds.congr fun i => ?_
    rw [Zoom.scale_T]
    have := Zoom.t_pos i
    field_simp

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
