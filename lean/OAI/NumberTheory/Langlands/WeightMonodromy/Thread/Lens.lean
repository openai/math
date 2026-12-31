module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Refract
import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Scenario
import OAI.NumberTheory.Langlands.Bose.Placements
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Dilated points lie on rays -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

open Bose Tensor _root_.Filter Topology Matrix Kronecker Classical
open scoped Ac

variable {K : Type} [Field K] {T : Thermal K} {A B D E : Row Wires}

variable {x y : T.Raw A}

private lemma single_price [ThreadAPI] (hs : T.Single) (hx : x.Good) (hy : y.Good)
    {J : ℝ} (hJ : 0 < J) :
    ∃ q, T.Prices x y J q := by
  let a : T.Scenario := omega.cls (fun _ => ofNonempty)
  obtain ⟨C,hC⟩ := T.rawLaw.price_bounded hx hy hJ
  have ht := a.tends_q x y J
  have hb : a.q x y J ∈ Set.Icc (↑(-C) : EReal) C :=
    isClosed_Icc.mem_of_tendsto ht (hC.mono fun _ hi => hi _)
  have ll := (lt_of_lt_of_le (EReal.bot_lt_coe _) hb.1).ne'
  have uu := (lt_of_le_of_lt hb.2 (EReal.coe_lt_top _)).ne
  refine ⟨(a.q x y J).toReal, ?_⟩
  unfold Prices
  rw [EReal.coe_toReal uu ll]
  refine (ht.comp T.tendsto_trial).congr ?_
  rintro ⟨i,w⟩
  exact congrArg _ ((hs i).allEq _ _)

variable [SheetAPI]
    {s t a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a+b=1) (ht : t = a*s+b)
include ha hb hab ht

private lemma blend_price (x : T.Raw A) {J L H : ℝ} (e : J = a*L+b*H) (i u) :
    T.price (x.ray t) x J i u ≤
      a * T.price (x.ray s) x L i u + b * T.price x x H i u := by
  let w := T.tag i u
  have hx : Sheet.Blend a b ((x.dn i w).dilate s) (x.dn i w) ((x.dn i w).dilate t) := by
    nth_rw 2 [← Sheet.dilate_one (x.dn i w)]
    unfold Sheet.dilate
    rw [show t = a*s+b*1 by simpa]
    simpa only [smul_smul, ← add_smul] using
      Sheet.Blend.place_scale (a:=a) (b:=b) (x.dn i w) (s • ·) ((1:ℝ) • ·) s 1
  have hp := T.law i u
  have hz := hp.sheet.blend (T.side i u) (Price.flatGap_dist hp.gap_eq) ha.le hb.le hab
    (blend_connect hx (.refl hab (x.up i w)) (i.s * L) (i.s * H))
  rw [show a * (i.s * L) + b * (i.s * H) = i.s * J by rw [e]; ring] at hz
  let d := logCard (A.Raw i.n)
  apply (trim_mono i (J * d) hz).trans
  rw [show J*d=a*(L*d)+b*(H*d) by rw [e];ring, trim_add, trim_mul _ _ _ ha.le, trim_mul _ _ _ hb.le]
  exact le_rfl


variable [ThreadAPI] (h : T.Homogeneous) (h1 : T.Single)
    (hx : x.Good) (ax : x.Anchored) (hs : 0 < s)
include h h1 hx ax hs

private lemma approach_price {k L : ℝ} (hk : a < k) (hL : 0 < L) :
    T.Q (x.ray t) x (k*L)-1 ≤ a/k * (T.Q (x.ray s) x L-1) := by
  have ht' : 0 < t := ht ▸ by positivity
  have kp := ha.trans hk
  let H := ((k-a)*L)/b
  have hH : 0 < H := div_pos (mul_pos (sub_pos.mpr hk) hL) hb
  obtain ⟨v,hv⟩ := single_price h1 (good_ray h ht' hx ax) hx (mul_pos kp hL)
  obtain ⟨u,hu⟩ := single_price h1 (good_ray h hs hx ax) hx hL
  have hz : v ≤ a*u := by
    have e : k*L = a*L+b*H := by
      unfold H
      rw [mul_div_cancel₀ _ hb.ne']
      ring
    have g := hx.prices_self hH
    have ta := EReal.Tendsto.const_mul hu (.inl (EReal.coe_ne_bot a)) (.inl (by simp))
    have tb := EReal.Tendsto.const_mul g (.inl (EReal.coe_ne_bot b)) (.inl (by simp))
    rw [← EReal.coe_mul] at ta tb
    apply EReal.coe_le_coe_iff.mp
    simpa using le_of_tendsto_of_tendsto hv
      (tends_sum ta tb (EReal.coe_lt_top _) (by simp))
      (.of_forall (fun _ => blend_price ha hb hab ht x e _ _))

  rw [hv.Q_eq,hu.Q_eq]
  have hx' := convexOn_exp.2 (Set.mem_univ (u/L)) (Set.mem_univ 0)
    (div_pos ha kp).le (sub_nonneg.mpr ((div_le_one kp).mpr hk.le)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hx'
  have he : Real.exp (v/(k*L)) ≤ Real.exp (a/k * (u/L)) := by
    rw [Real.exp_le_exp,div_mul_div_comm]
    exact div_le_div_of_nonneg_right hz (mul_pos kp hL).le
  linarith


variable (M : Model T)

private lemma approach :
    dist (M.pt (x.ray t)) (M.pt x) ≤ a * dist (M.pt (x.ray s)) (M.pt x) := by
  have ht' : 0 < t := ht ▸ by positivity
  rw [← sq_le_sq₀ dist_nonneg (by positivity),mul_pow]
  rw [← div_le_div_iff_of_pos_right (show (0:ℝ)<2 by norm_num),mul_div_assoc,sq a]
  have hta : Tendsto (fun k => k) (𝓝[>] a) (𝓝 a) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  apply ge_of_tendsto ((hta.mul_const a).mul_const _)
  filter_upwards [self_mem_nhdsWithin] with k hk
  have kp := ha.trans hk
  refine le_of_tendsto_of_tendsto
    ((M.expansion (good_ray h ht' hx ax) hx).comp (tendsto_id.const_mul_atTop kp))
    ((M.expansion (good_ray h hs hx ax) hx).const_mul _) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
  simp only [Function.comp_apply,id_eq]
  rw [(radial h ht' M hx ax).1, (radial h hs M hx ax).1]
  apply (mul_le_mul_of_nonneg_left
    (sub_le_sub (approach_price ha hb hab ht h h1 hx ax hs hk hL) le_rfl)
    (sq_nonneg _)).trans
  rw [show t = a*s+(1-a) by rw [ht]; congr 1; linarith]
  apply le_of_eq
  field_simp
  ring

omit ha hb hab ht hs

theorem ray_interp (h0 : 0 < t) (ht' : t ≤ 1) :
    M.pt (x.ray t) = interp 0 (M.pt x) t := by
  apply eq_interp h0.le ht'
  · rw [(radial h h0 M hx ax).2,dist_comm]
  have ht0 : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ha : Tendsto (fun r : ℝ => 1-t+r+r) (𝓝[>] 0) (𝓝 (1-t)) := by
    simpa using (ht0.const_add (1-t)).add ht0
  apply ge_of_tendsto (ha.mul_const _)
  filter_upwards [self_mem_nhdsWithin, ht0.eventually (gt_mem_nhds h0)] with r hr hr'
  let a := 1-t+r
  have hp : 0 < a := add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht') hr
  have hs : 0 < r/a := div_pos hr hp
  refine (approach hp (sub_pos.mpr hr') (by dsimp [a];ring)
    (by rw [mul_div_cancel₀ _ hp.ne']; ring) h h1 hx ax hs M).trans ?_
  apply (mul_le_mul_of_nonneg_left (dist_triangle _ 0 _) hp.le).trans
  rw [(radial h hs M hx ax).2, dist_comm (M.pt x) 0]
  rw [mul_add, ← mul_assoc,mul_div_cancel₀ _ hp.ne']
  exact le_of_eq (by dsimp [a]; ring)


end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Thermal Bose Tensor _root_.Filter Classical

theorem homogeneity_of_thread [SheetAPI] [ThreadAPI] : HomogeneityAPI where
  anchored_test _ _ _ := ⟨{0}, Eventually.of_forall fun _ _ =>
    ⟨Sheet.support_single (by simp),Sheet.support_single (by simp)⟩⟩
  anchored_polygon T A P := by
    refine ⟨P.base, Eventually.of_forall fun _ _ => ?_⟩
    simp only [polygon,Raw.pair,Sheet.support_shift]
    exact ⟨support_labels .., support_labels ..⟩
  anchored_act hx e := by
    obtain ⟨s,h⟩ := hx
    exact ⟨s,h.mono fun _ hi t => by simpa only [Raw.act,Sheet.support_map] using hi t⟩

  anchored_shift hx c := by
    obtain ⟨s,h⟩ := hx
    exact ⟨s,h.mono fun _ hi t => by simpa only [Raw.shift,Sheet.support_shift] using hi t⟩
  anchored_mul hx hy := by
    obtain ⟨s,h⟩ := hx
    obtain ⟨u,g⟩ := hy
    refine ⟨s ∪ u, ?_⟩
    filter_upwards [h,g] with i h g t
    exact ⟨Sheet.support_zipWith ((h t).1.trans Finset.subset_union_left)
      ((g t).1.trans Finset.subset_union_right),
      Sheet.support_zipWith ((h t).2.trans Finset.subset_union_left)
      ((g t).2.trans Finset.subset_union_right)⟩
  homogeneous M h1 h := by
    intro A x y hx hy ax ay t ht ht'
    rcases ht.eq_or_lt with rfl|ht
    · simp
    rw [← ray_interp h h1 hx ax M ht ht', ← ray_interp h h1 hy ay M ht ht']
    exact (eq_ray h ht M hx ax hy ay).2

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
