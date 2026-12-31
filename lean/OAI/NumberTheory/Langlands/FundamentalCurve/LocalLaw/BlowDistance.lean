module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.BallGeometry

/-!
# Off-tie distances from ball densities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open Set Metric Filter Topology _root_.MeasureTheory
open scoped Pointwise ENNReal

variable {D : Type} [Group D] [MetricSpace D] [MeasurableSpace D] [Setup D] [BallGeometry D]

local notation "ofR" => ENNReal.ofReal
local notation "n" => ballDim D

/-- Radial coordinate. -/
def radial (x : D) := Real.exp (-time x / n)

lemma radial_pos (x : D) : 0 < radial x := Real.exp_pos _

@[simp] lemma radial_one : radial (1:D) = 1 := by simp [radial]

lemma radial_mul (x y : D) : radial (x*y) = radial x * radial y := by
  rw [radial,time_mul,neg_add,add_div,Real.exp_add]; rfl

lemma radial_inv (x : D) : radial x⁻¹ = (radial x)⁻¹ := by
  rw [radial,time_inv,neg_div,Real.exp_neg]; rfl

lemma continuous_radial : Continuous (radial (D:=D)) :=
  Real.continuous_exp.comp (continuous_time.neg.div_const _)

lemma radial_far : Tendsto (radial (D:=D)) (comap time atTop) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    ((tendsto_neg_atBot_iff.mpr tendsto_comap).atBot_div_const
      (by exact_mod_cast BallGeometry.pos (D:=D)))

lemma radial_pow (x : D) : (radial x) ^ n = scale x⁻¹ := by
  rw [radial, ← Real.exp_nat_mul,mul_div_cancel₀,scale,time_inv]
  exact_mod_cast ballDim_ne D

lemma radial_pow_scale (x : D) : ofR (radial x) ^ n * ofR (scale x) = 1 := by
  rw [← ENNReal.ofReal_pow (radial_pos _).le,radial_pow, ← ENNReal.ofReal_mul (scale_pos _).le,
    ← scale_mul, inv_mul_cancel,scale_one,ENNReal.ofReal_one]

/-- Candidate distance. -/
def raw (μ : Measure D) (x : D) := (low μ vol x)⁻¹ ^ ((n:ℝ)⁻¹)

lemma raw_pow (μ : Measure D) (x : D) : raw μ x ^ n = (low μ vol x)⁻¹ :=
  ENNReal.rpow_inv_natCast_pow (ballDim_ne _) _

lemma low_raw (μ : Measure D) (x : D) : low μ vol x = (raw μ x ^ n)⁻¹ := by
  rw [raw_pow, inv_inv]

lemma raw_le (μ : Measure D) (x : D) {u : ℝ} (hu : 0 < u) :
    raw μ x ≤ ofR u ↔ 1 ≤ liminf (ratio μ x u) (𝓝[>] 0) := by
  rw [← ENNReal.pow_le_pow_left_iff (ballDim_ne D), raw_pow,liminf_ratio _ _ hu,
    ENNReal.inv_le_iff_le_mul (fun h => (ENNReal.pow_ne_top ENNReal.ofReal_ne_top h).elim)
      (fun _ => pow_ne_zero _ (ENNReal.ofReal_pos.mpr hu).ne'),
    mul_comm]

variable {μ ν ρ : Measure D} {x y : D}

lemma raw_restrict {V : Set D} (v : V ∈ 𝓝 x) : raw (μ.restrict V) x = raw μ x := by
  rw [raw,raw,low_restrict v]

omit [BallGeometry D] in
lemma lim_scale_mul (x : D) (a : ℝ≥0∞) :
    Tendsto (fun c => ofR c * a) (𝓝[<] (scale x)) (𝓝 (ofR (scale x) * a)) :=
  (ENNReal.continuousAt_mul_const (.inr (ENNReal.ofReal_pos.mpr (scale_pos _)).ne')).tendsto.comp
    (ENNReal.continuous_ofReal.continuousWithinAt)

/-- One direction of reversal. -/
lemma raw_reverse {U : Set D} (hx : U ∈ 𝓝 x)
    (rev : ∀ K, IsCompact K → K ⊆ U → ∀ c, (∀ d ∈ K, c ≤ scale d⁻¹) → ofR c * μ K ≤ ν K⁻¹) :
    ofR (radial x) * raw ν x⁻¹ ≤ raw μ x := by
  rw [← ENNReal.pow_le_pow_left_iff (ballDim_ne D), mul_pow, raw_pow, raw_pow,
    ← inv_inv (ofR (radial x) ^ n), ← ENNReal.mul_inv,
    ENNReal.inv_le_inv]
  swap
  · exact .inl (ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  swap
  · exact .inl (ENNReal.inv_ne_top.mpr (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (radial_pos _)).ne'))
  rw [← ENNReal.ofReal_pow (radial_pos _).le, radial_pow,
    mul_comm, ← ENNReal.div_le_iff (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (scale_pos _)).ne'),
    div_eq_mul_inv, inv_inv, mul_comm]
  refine le_of_tendsto (lim_scale_mul x⁻¹ _) ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  rw [low,low, ← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_closedBall' hx, eventually_closedBall'
    (((continuous_scale.comp continuous_inv).tendsto x) (le_mem_nhds hc))]
    with r s b
  rw [vol_closedBall,vol_closedBall, ← inv_closedBall, div_eq_mul_inv, ← mul_assoc]
  exact ENNReal.div_le_div_right (rev _ (isCompact_closedBall ..) s c (fun _ z => b z)) _

lemma radFlip {A B : ℝ≥0∞} (h : ofR (radial x⁻¹) * A ≤ B) :
    A ≤ ofR (radial x) * B := by
  have e := mul_le_mul_right h (ofR (radial x))
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (radial_pos _).le, ← radial_mul, mul_inv_cancel,
    radial_one, ENNReal.ofReal_one, one_mul] at e

lemma min_div_le {A B C m d : ℝ≥0∞} (h : min A (m*B) ≤ C) :
    min (A/d) (m * (B/d)) ≤ C/d := by
  rw [div_eq_mul_inv,div_eq_mul_inv,← mul_assoc]
  rw [← (show Monotone (· * d⁻¹) from fun _ _ h => mul_le_mul_left h _).map_min]
  exact mul_le_mul_left h _

lemma MassTriangle.ratio {U V W : Set D} (h : MassTriangle U V W μ ν ρ)
    (hx : U ∈ 𝓝 x) (hy : V ∈ 𝓝 y) (hxy : W ∈ 𝓝 (x*y)) (u v : ℝ) :
    min (liminf (ratio μ x u) (𝓝[>] 0))
      (ofR (scale x) * liminf (ratio ν y v) (𝓝[>] 0)) ≤
        liminf (ratio ρ (x*y) (u+v)) (𝓝[>] 0) := by
  refine le_of_tendsto (tendsto_const_nhds.min (lim_scale_mul x _)) ?_
  filter_upwards [self_mem_nhdsWithin] with c hc
  rw [← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top, ← liminf_min]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_closedBall (a:=u) hx, eventually_closedBall (a:=v) hy,
    eventually_closedBall (a:=u+v) hxy,
    eventually_closedBall (a:=u) ((continuous_scale.tendsto x) (le_mem_nhds hc))]
    with r i j k b
  have sub : closedBall x (u*r) * closedBall y (v*r) ⊆ closedBall (x*y) ((u+v)*r) := by
    rw [add_mul]; exact mul_closedBall ..
  exact min_div_le ((h (isCompact_closedBall ..) i (isCompact_closedBall ..) j
    (sub.trans k) c (fun _ z => b z)).trans (measure_mono sub))

lemma add_le_of_above {A B C r : ℝ≥0∞} (pr : 0 < r) (fr : r ≠ ∞)
    (h : ∀ u v, 0 < u → 0 < v → A ≤ ofR u → B ≤ ofR v → C ≤ ofR u + r * ofR v) :
    C ≤ A + r * B := by
  rcases eq_or_ne A ∞ with e | e
  · simp [e]
  rcases eq_or_ne B ∞ with f | f
  · simp [f,pr.ne']
  have t (X : ℝ≥0∞) (fin : X ≠ ∞) : Tendsto (fun a => ofR (X.toReal + a)) (𝓝[>] 0) (𝓝 X) := by
    simpa [fin,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_nhdsWithin_of_tendsto_nhds (continuous_id'.tendsto (0:ℝ))).const_add X.toReal)
  refine ge_of_tendsto ((t A e).add (((ENNReal.continuous_const_mul fr).tendsto B).comp (t B f))) ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  refine h _ _ (by positivity) (by positivity) ?_ ?_
  · exact (ENNReal.ofReal_toReal e).ge.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right ha.le))
  · exact (ENNReal.ofReal_toReal f).ge.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right ha.le))

lemma MassTriangle.raw_triangle {U V W : Set D} (h : MassTriangle U V W μ ν ρ)
    (hx : U ∈ 𝓝 x) (hy : V ∈ 𝓝 y) (hxy : W ∈ 𝓝 (x*y)) :
    raw ρ (x*y) ≤ raw μ x + ofR (radial x) * raw ν y := by
  have r := radial_pos x
  refine add_le_of_above (ENNReal.ofReal_pos.mpr r) ENNReal.ofReal_ne_top ?_
  intro u v hu hv a b
  have p := mul_pos r hv
  rw [← ENNReal.ofReal_mul r.le, ← ENNReal.ofReal_add hu.le p.le, raw_le _ _ (add_pos hu p)]
  refine le_trans (le_min ((raw_le _ _ hu).mp a) ?_) (h.ratio hx hy hxy u (radial x * v))
  rw [liminf_ratio _ _ p, ENNReal.ofReal_mul r.le,mul_pow, mul_assoc (_ ^ _) _ _,
    ← mul_assoc, mul_comm _ (_ ^ _), radial_pow_scale, one_mul, ← liminf_ratio _ _ hv]
  exact (raw_le _ _ hv).mp b

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw
