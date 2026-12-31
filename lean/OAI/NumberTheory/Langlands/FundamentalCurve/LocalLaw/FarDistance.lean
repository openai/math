module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.BlowDistance
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.EdgeOps
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Explodes

/-!
# Self mass at high times and the radial distance bounds
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Metric Filter Topology _root_.MeasureTheory
open scoped Pointwise ENNReal

variable {D : Type} [Group D] [MetricSpace D] [MeasurableSpace D] [Setup D]

local notation "ofR" => ENNReal.ofReal
local notation "n" => ballDim D

variable (D) in
def diagonal : Measure D := lam.restrict off

lemma local_diagonal : LocalOn off (diagonal D) :=
  (locFin_lam.mono off_sub).restrict isOpen_off.measurableSet

lemma diagonal_apply {K : Set D} (s : K ⊆ off) :
    diagonal D K = lam K := by
  rw [diagonal, Measure.restrict_apply' isOpen_off.measurableSet,
    inter_eq_self_of_subset_left s]

local notation "far" => comap (time : D → ℝ) atTop

lemma far_shift {K : Set D} (k : IsCompact K) {P : D → Prop} (h : ∀ᶠ x in far, P x) :
    ∀ᶠ a in far, ∀ x ∈ K, P (a*x) := by
  obtain ⟨S,m,s⟩ := h
  obtain ⟨t,ht⟩ := mem_atTop_sets.mp m
  obtain ⟨b,hb⟩ := k.bddBelow_image continuous_time.continuousOn
  filter_upwards [tendsto_comap.eventually (eventually_ge_atTop (t-b))] with a ha x hx
  apply s
  exact ht _ (by rw [time_mul]; exact (sub_le_iff_le_add.mp ha).trans (add_le_add le_rfl (hb ⟨x,hx,rfl⟩)))

lemma eventually_off : ∀ᶠ x in far, x ∈ off :=
  (tendsto_comap.eventually (eventually_gt_atTop 0)).mono fun _ hx => hx.ne'

variable [BallGeometry D]

lemma far_ball (r : ℝ) {P : D → Prop} (h : ∀ᶠ x in far, P x) :
    ∀ᶠ a in far, ∀ x ∈ closedBall a r, P x := by
  filter_upwards [far_shift (isCompact_closedBall (1:D) r) h] with a ha x hx
  simpa using ha (a⁻¹*x) (by
    rw [mem_closedBall,← BallGeometry.left a,mul_inv_cancel_left,mul_one]; exact hx)

omit [BallGeometry D] in
private lemma vague_lam [AtInfinity D] :
    Vague univ far (fun a => lam.map (a⁻¹ * ·)) vol := by
  intro f hf
  simp only [integral_map (measurable_const_mul _).aemeasurable
    hf.continuous.aestronglyMeasurable]
  exact (realHyp D).farLaw _ hf.continuous hf.hasCompactSupport

private lemma ball_diag (r : ℝ) :
    ∀ᶠ a in far, diagonal D (closedBall a r) = lam.map (a⁻¹ * ·) (closedBall 1 r) := by
  filter_upwards [far_ball r eventually_off] with a ha
  rw [diagonal_apply (fun x => ha x), Measure.map_apply (measurable_const_mul _) measurableSet_closedBall]
  congr 1
  ext x
  rw [mem_preimage,mem_closedBall,mem_closedBall]
  simp only [← BallGeometry.left a (a⁻¹*x) 1,mul_inv_cancel_left,mul_one]

variable [AtInfinity D]

lemma eventually_large {r s : ℝ} (hrs : r < s) {b : ℝ≥0∞} (hb : b < ballVol D r) :
    ∀ᶠ a in far, b < diagonal D (closedBall a s) := by
  filter_upwards [vague_lam.eventually_lt isOpen_univ (LocFin.of_instance ..)
    isOpen_ball (subset_univ _) (hb.trans_le (measure_mono (closedBall_subset_ball hrs))),
    ball_diag s] with a h e
  rw [e]; exact h.trans_le (measure_mono ball_subset_closedBall)

lemma eventually_small {r : ℝ} {b : ℝ≥0∞} (hb : ballVol D r < b) :
    ∀ᶠ a in far, diagonal D (closedBall a r) < b := by
  have fin : ∀ W ⊆ univ, IsCompact W → ∀ᶠ a in far, lam.map (a⁻¹ * ·) W < ⊤ := by
    intro W _ k
    filter_upwards [far_shift k eventually_off] with a h
    rw [Measure.map_apply (measurable_const_mul _) k.measurableSet]
    exact locFin_lam ((Homeomorph.mulLeft a⁻¹).isProperMap.isCompact_preimage k)
      (fun x hx => off_sub (by simpa using h _ hx))
  filter_upwards [vague_lam.eventually_gt_of isOpen_univ (LocFin.of_instance ..) fin
    (isCompact_closedBall 1 r) (subset_univ _) hb, ball_diag r] with a h e
  rwa [e]

/-- Cannot be cheaper than one uniformly toward positive infinity. -/
lemma not_far_cheap {t : ℝ≥0∞} (ht : t < 1)
    (h : ∀ᶠ a in far, raw (diagonal D) a ≤ t) : False := by
  let c := (t ^ n)⁻¹
  have c1 : 1 < c := by
    have e : t ^ n < (1:ℝ≥0∞)^n := ENNReal.pow_lt_pow_left (ballDim_ne D) ht
    simpa only [one_pow,inv_one] using ENNReal.inv_lt_inv.mpr e
  have small : ballVol D 1 < c * ballVol D 1 :=
    (one_mul (ballVol D 1)).symm.trans_lt
      ((ENNReal.mul_lt_mul_iff_left (ballVol_pos D zero_lt_one).ne' (ballVol_fin D _)).mpr c1)
  obtain ⟨a,s,U,L⟩ := ((eventually_small small).and
    ((far_ball 1 eventually_off).and (far_ball 1 h))).exists
  apply s.not_ge
  refine le_trans ?_ (local_diagonal.low_le (ν:=vol) isOpen_off _)
  rw [withDensity_apply _ measurableSet_closedBall, Measure.restrict_restrict measurableSet_closedBall,
    inter_eq_self_of_subset_left (fun x => U x), ← vol_closedBall a, ← setLIntegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  rw [low_raw]
  exact ENNReal.inv_le_inv.mpr (ENNReal.pow_le_pow_left (L x hx))

omit [BallGeometry D] in
lemma diagonal_reverse (K : Set D) (k : IsCompact K) (s : K ⊆ off)
    (c : ℝ) (low : ∀ d ∈ K, c ≤ scale d⁻¹) :
    ofR c * diagonal D K ≤ diagonal D K⁻¹ := by
  refine transform_lower local_diagonal.loc local_diagonal.loc isOpen_off
    (p := Inv.inv) (w := fun d => scale d⁻¹) ?_
    k.measurableSet k.inv (fun x hx => by simpa using inv_off (s hx))
      (fun x hx => by simpa) low
  intro f hf
  have h : NTest off (checkTest f) := by
    rw [← allowed_one] at hf ⊢
    exact hf.checkTest
  refine ⟨h, ?_⟩
  change (∫ d, checkTest f d ∂lam.restrict off) ≤ _
  rw [diagonal,h.restrict,hf.restrict]
  exact ((realHyp D).reversal f (hf.toTestOn.mono off_sub)).le

omit [BallGeometry D] [AtInfinity D] in
lemma tendsto_mul_far (x : D) : Tendsto (x * ·) far far := by
  rw [tendsto_comap_iff]
  simp only [Function.comp_def,time_mul]
  exact tendsto_atTop_add_const_left _ _ tendsto_comap

variable {x : D}

private lemma ball_lower
    (tri : MassTriangle off off off (diagonal D) (diagonal D) (diagonal D))
    {r s r' s' c : ℝ} (hr : r < r') (hs : s < s') (pr : 0 < r') (pc : 0 < c)
    (off' : closedBall x (r'+s') ⊆ off)
    (hc : ∀ d ∈ closedBall x (r'+s'), c ≤ scale d) :
    min (ballVol D r) (ofR c * ballVol D s) ≤ diagonal D (closedBall x (r'+s')) := by
  let m := diagonal D (closedBall x (r'+s'))
  by_contra! bad
  have div (a) : m / ofR c < a ↔ m < ofR c * a := by
    rw [ENNReal.div_lt_iff (.inl (ENNReal.ofReal_pos.mpr pc).ne') (.inl ENNReal.ofReal_ne_top),
      mul_comm]
  obtain ⟨b,h₁,k,h₂,l⟩ := ((eventually_large hr (lt_min_iff.mp bad).1).and
    ((far_ball r' eventually_off).and ((tendsto_mul_far x⁻¹).eventually
      ((eventually_large hs ((div _).mpr (lt_min_iff.mp bad).2)).and
        (far_ball s' eventually_off))))).exists
  let K := closedBall b r'
  let L := closedBall (x⁻¹*b) s'
  have prod : K * L⁻¹ ⊆ closedBall x (r'+s') := by
    rw [show L⁻¹ = _ from inv_closedBall _ _]
    simpa using mul_closedBall b (x⁻¹*b)⁻¹ r' s'
  have ck : IsCompact K := isCompact_closedBall ..
  have cl : IsCompact L := isCompact_closedBall ..
  obtain ⟨d,hd,i⟩ := ck.exists_isMinOn ⟨b,mem_closedBall_self pr.le⟩ continuous_scale.continuousOn
  have h := tri ck (fun v => k v) cl.inv
    (fun v hv => by simpa using inv_off (l _ hv))
    (prod.trans off') (scale d) (fun _ z => i z)
  have low := diagonal_reverse L cl (fun v => l v) (c / scale d) fun y hy =>
    (div_le_iff₀' (scale_pos d)).mpr (by
      rw [← scale_mul]; exact hc _ (prod (mul_mem_mul hd (by simpa))))
  have e : ofR (scale d) * ofR (c / scale d) = ofR c := by
    rw [← ENNReal.ofReal_mul (scale_pos d).le,mul_div_cancel₀ c (scale_pos d).ne']
  have lt : m < ofR (scale d) * diagonal D L⁻¹ :=
    ((div _).mp h₂).trans_le (by rw [← e,mul_assoc]; exact mul_le_mul_right low _)
  exact (lt_min h₁ lt).not_ge (h.trans (measure_mono prod))

lemma diagonal_upper (tri : MassTriangle off off off (diagonal D) (diagonal D) (diagonal D))
    (hx : x ∈ off) :
    raw (diagonal D) x ≤ 1 + ofR (radial x) := by
  have r := radial_pos x
  let u (t : ℝ) := 1 + t
  let v (t : ℝ) := radial x + t
  have t : Tendsto (fun t => ofR (u t + v t)) (𝓝[>] (0:ℝ)) (𝓝 (1 + ofR (radial x))) := by
    have a : Continuous (fun t => ofR (u t + v t)) := ENNReal.continuous_ofReal.comp
      (show Continuous (fun t => u t + v t) by unfold u v; fun_prop)
    simpa [u,v,ENNReal.ofReal_add zero_le_one r.le] using
      (tendsto_nhdsWithin_of_tendsto_nhds (a.tendsto 0))
  refine ge_of_tendsto t ?_
  filter_upwards [self_mem_nhdsWithin] with t (pt : 0 < t)
  have pu : 0 < u t := add_pos zero_lt_one pt
  rw [raw_le _ _ (add_pos pu (add_pos r pt))]
  have eq : (1:ℝ≥0∞) = min 1 (ofR (scale x) * (ofR (radial x) ^ n)) := by
    rw [mul_comm, radial_pow_scale, min_self]
  rw [eq]
  refine le_of_tendsto (tendsto_const_nhds.min (lim_scale_mul x _)) ?_
  filter_upwards [Ioo_mem_nhdsLT (scale_pos x)] with c hc
  have t' := (tendsto_const_nhds (x := (1:ℝ≥0∞))).min
    (((ENNReal.continuous_const_mul (a:=ofR c) ENNReal.ofReal_ne_top).tendsto _).comp
      (ballVol_scale D r))
  refine t'.liminf_eq ▸ liminf_le_liminf ?_
  filter_upwards [eventually_closedBall (a:=u t + v t) (isOpen_off.mem_nhds hx),
    eventually_closedBall (a:=u t + v t) ((continuous_scale.tendsto x) (le_mem_nhds hc.2)),
    self_mem_nhdsWithin] with a off' low (pa : 0 < a)
  have h₁ : a < u t * a := by
    simp [u,add_mul,mul_pos pt pa]
  have h₂ : radial x * a < v t * a :=
    mul_lt_mul_of_pos_right (lt_add_of_pos_right _ pt) pa
  have e : ballVol D a / ballVol D a = 1 := ENNReal.div_self (ballVol_pos D pa).ne' (ballVol_fin D _)
  rw [ratio, ← e]
  apply min_div_le
  rw [add_mul] at off' low ⊢
  exact ball_lower tri h₁ h₂ (mul_pos pu pa) hc.1 off' (fun _ z => low z)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
