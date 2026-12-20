module

public import OAI.NumberTheory.RankCircuits.Aero.Raw

/-! # Isolated wire asymptotics -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]


lemma space {z : Sensor K α} (h : 0 ≤ z.size) :
    dist z.plus z.minus = 2*z.size := by
  rw [Real.dist_eq,Sensor.plus,Sensor.minus,show z.center+_ -_ = 2*z.size by ring,
    abs_of_nonneg (by positivity)]

/-- Characteristic span per score gap. -/
def reach (b : Band) : ℝ := 2/(b.a+b.b)

lemma reach_pos (b) : 0 < reach b := div_pos zero_lt_two (add_pos b.pos b.pos')

/-- Linear nominal trim. -/
def ideal (t : ℝ) (z : Sensor K α) :=
  2*z.size * (Real.log t + Real.log (reach z.band))


lemma hinge_limit {ι : Type*} {u : Filter ι} {t D : ι → ℝ} {a c : ℝ}
    (ht : Tendsto t u atTop) (hd : Tendsto D u (𝓝 a)) (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun i => hingeCost (D i) (c/t i) - D i * Real.log (t i)) u
      (𝓝 (a * Real.log (a / c))) := by
  have hz : Tendsto (fun i => -(c/t i)/D i) u (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using! ((tendsto_const_nhds (x:=c)).div_atTop ht).neg.div hd ha.ne'
    · filter_upwards [ht.eventually (eventually_gt_atTop 0),hd.eventually_const_lt ha] with i hi h
      exact ne_of_lt (div_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hc hi)) h)
  have h1 := (Real.hasDerivAt_exp 0).tendsto_slope.comp hz
  rw [Real.exp_zero] at h1
  have h2 := hd.mul (((h1.mul ((tendsto_const_nhds (x:=c)).div hd ha.ne')).log (by positivity)).neg)
  rw [one_mul, ← Real.log_inv,inv_div] at h2
  refine h2.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),hd.eventually_const_lt ha] with i hi h
  rw [Function.comp_apply,slope_def_field,Real.exp_zero,sub_zero,hingeCost]
  have hn := sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hc hi)) h))
  simp only [Pi.div_apply]
  rw [show (_ - 1) / _ * (_ / _) = (1 - Real.exp (-(c/t i)/D i)) * t i by field_simp; ring,
    Real.log_mul hn.ne' hi.ne']
  ring


lemma high {v : AbsoluteValue L ℝ} {na k} (p : PF.Rep S v na k) :
    Tendsto (fun i => (i.t:ℝ)) p.f atTop := tendsto_natCast_atTop_atTop.comp p.good.temp

lemma hinge_core {v : AbsoluteValue L ℝ} {na k} (p : PF.Rep S v na k) {x y a c : ℝ}
    (h : dist x y = a) (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun i => hingeCost (i.price.dist (S.core x) (S.core y)) (c/i.t)
      - a * Real.log i.t) p.f (𝓝 (a * Real.log (a / c))) := by
  subst a
  have f := (hinge_limit (high p) (p.good.step (.core x y)) ha hc).add (p.good.core_fast x y)
  rw [add_zero] at f
  exact f.congr (fun _ => by ring)


lemma exact_core {v : AbsoluteValue L ℝ} {k} (p : PF.Rep S v true k) (x y : ℝ) :
    ∀ᶠ i in p.f, i.price.dist (S.core x) (S.core y) = dist x y := by
  filter_upwards [p.good.core rfl (max |x| |y|)] with i h
  exact h x (abs_le.mp (le_max_left ..)) y (abs_le.mp (le_max_right ..))

namespace Inner

variable (d : Inner K L) (p : d.Rep S) {z : Sensor K α}

lemma hinge_sensor (hz : 0 ≤ z.size) {c : ℝ} (hc : 0 < z.size → 0 < c) :
    Tendsto (fun i => hingeCost ((d.price i).d (S.core z.plus) (S.core z.minus)) (c/i.t)
      - 2*z.size * Real.log i.t)
      p.f (𝓝 (2*z.size * Real.log (2*z.size/c))) := by
  rcases hz.eq_or_lt with e|e
  · apply tendsto_const_nhds.congr'
    filter_upwards [exact_core p z.plus z.minus] with i h
    rw [space hz] at h
    rw [show (d.price i).d _ _ = _ from h]
    simp [hingeCost,← e]
  exact hinge_core p (space hz) (mul_pos zero_lt_two e) (hc e)

lemma trim_limit (hz : 0 ≤ z.size) :
    Tendsto (fun i => d.trim i z - 2*z.size * Real.log i.t)
      p.f (𝓝 (2*z.size * Real.log (reach z.band))) := by
  have e : 2*z.size * Real.log (reach z.band) =
      2*z.size * Real.log (2*z.size/(z.size*(z.band.a+z.band.b))) := by
    by_cases h : z.size = 0
    · simp [h]
    rw [mul_comm z.size, mul_div_mul_right _ _ h]; rfl
  rw [e]
  apply (d.hinge_sensor p hz (fun h => mul_pos h (add_pos z.band.pos z.band.pos'))).congr
  intro i
  simp only [trim,pulse,rear,front,mul_add,sub_neg_eq_add,add_div]
  rw [add_comm]

lemma trim_ideal (hz : 0 ≤ z.size) :
    Tendsto (fun i => d.trim i z - ideal i.t z) p.f (𝓝 0) := by
  simpa [ideal,mul_add,←sub_sub] using
    (d.trim_limit p hz).sub_const (2*z.size * Real.log (reach z.band))
