module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatWalkMotion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Clock barrier

On a disk, let σ be time minus step-clock plus gauge (the latter
nearly solves Δg = 1). Barrier combines σ² with an exponential
supercaloric term recouping the O(r²) loss.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

variable {k : Kind} {r : ℝ}

lemma radialScale_err (hr : r ∈ Ioc 0 1) (k) :
    |dial k r - r^2/4| ≤ r^3 / 4 := by
  have hp := hr.1
  cases k with
  | flat => rw [dial,sub_self,abs_zero]; positivity
  | hyp =>
    have hi : 1+r^2/2 ≤ Real.cosh r := by
      have h := Real.cosh_two_mul (r/2)
      rw [show 2*(r/2) = r by ring] at h
      linarith [Real.cosh_sq_sub_sinh_sq (r/2), pow_le_pow_left₀ (by positivity)
        (Real.self_le_sinh_iff.mpr (show 0 ≤ r/2 by positivity)) 2]
    rw [dial,abs_of_nonneg (by linarith)]
    have r2 := (mul_le_of_le_one_right hp.le hr.2)
    have e := le_of_abs_le (Real.abs_exp_sub_one_sub_id_le (x := r^2/2)
      (by rw [abs_of_nonneg (by positivity)]; linarith [hr.2]))
    linarith [Real.cosh_le_exp_half_sq r, mul_le_mul_of_nonneg_left hr.2
      (show 0 ≤ r^3 by positivity)]

lemma dial_le (hr : r ∈ Ioc 0 1) (k) : dial k r ≤ r^2 := by
  linarith [le_of_abs_le (radialScale_err hr k), mul_le_of_le_one_right (sq_nonneg r) hr.2, sq_nonneg r]

variable {p x : k.Plane}

lemma gauge_in (hx : x ∈ closedBall p r) : gauge p x ≤ dial k r := by
  rw [gauge,dist_comm]
  exact (radialScale_strict k).monotoneOn dist_nonneg (dist_nonneg.trans hx) hx

lemma gauge_r (hr : r ∈ Ioc 0 1) (hx : x ∈ closedBall p r) : gauge p x ≤ r :=
  (gauge_in hx).trans ((dial_le hr k).trans (by
    rw [sq]
    exact mul_le_of_le_one_right hr.1.le hr.2))

variable {m : Face k} {t T : ℝ}

lemma Grade.clock [Keel] (ht : t ∈ Icc 0 T) (hr : r ∈ Ioc 0 1)
    {c} (hc : dial k r ≤ c) (hx : x ∈ closedBall p r) :
    Grade m (fun u y => (u-c+gauge p y)^2) t x (-(4*(T+1)*r^2)) := by
  let f := fun z : ℝ => (t-c+z)^2
  obtain ⟨hn,h⟩ := m.lap_comp (φ := f) (m.nice_gauge p x) (by unfold f; fun_prop)
  have d : deriv f = fun z => 2*(t-c+z) := by
    funext z
    simpa using (((hasDerivAt_id' z).const_add (t-c)).fun_pow 2).deriv
  have dd : deriv (deriv f) (gauge p x) = 2 := by
    rw [d]
    simp
  rw [dd,d,(m.jets p x).1,(m.jets p x).2] at h
  have ct : ContinuousAt (fun z : ℝ × k.Plane => gauge p z.2) (t,x) :=
    ContinuousAt.comp (g := gauge p) (m.nice_gauge p x).cont continuous_snd.continuousAt
  refine ⟨(((continuousAt_fst.sub (continuousAt_const (y := c))).add ct).pow 2),
    hn, _,
    (((hasDerivAt_id' t).sub_const c).add_const (gauge p x)).fun_pow 2, ?_⟩
  change m.lap (f ∘ gauge p) x + _ ≤ _
  rw [h]
  norm_num
  have hp := gauge_nonneg p x
  have h2 := (gauge_in hx).trans (dial_le hr k)
  have hb : curv k * gauge p x ≤ gauge p x :=
    mul_le_of_le_one_left hp (by cases k <;> simp [curv])
  have ht' := ht.1.trans ht.2
  have h₁ : (curv k * gauge p x)*(t-c+gauge p x) ≤ r^2 * T :=
    (mul_le_mul_of_nonneg_left (by linarith [gauge_in hx,ht.2] : t-c+gauge p x ≤ T)
       (mul_nonneg (curv_nn k) hp)).trans (mul_le_mul_of_nonneg_right (hb.trans h2) ht')
  have h₂ : gauge p x * (1 + curv k * gauge p x) ≤ r^2 * 2 := by
    exact mul_le_mul h2 (by linarith [gauge_r hr hx, hr.2])
      (by linarith [mul_nonneg (curv_nn k) hp]) (sq_nonneg _)
  linarith

@[expose] def barrierRate (a T : ℝ) := rate (2*(2*a)) + 2*(T+1)

@[expose] def chime (q : k.Plane) (a T δ j t : ℝ) (x : k.Plane) :=
  δ⁻¹ * j^2 + 2*δ * plume q (2*(2*a)) 0 (barrierRate a T) t x

variable {a δ : ℝ}

lemma barrierRate_nn (ha : 0 ≤ a) (hT : 0 ≤ T) : 0 ≤ barrierRate a T :=
  add_nonneg (rate_nonneg (by positivity)) (by positivity)

lemma grade_timeBarrier [Keel] (ha : 0 ≤ a) (ht : t ∈ Icc 0 T) (hr : r ∈ Ioc 0 1)
    (hd : r ≤ δ) {c} (hc : dial k r ≤ c) (hx : x ∈ closedBall p r) (q) :
    Grade m (fun u y => chime q a T δ (u-c+gauge p y) u y) t x 0 := by
  have d := hr.1.trans_le hd
  have hT := ht.1.trans ht.2
  have hb : 0 ≤ 2*(2*a) := by positivity
  have g : Grade m (plume q (2*(2*a)) 0 (barrierRate a T)) t x (2*(T+1)) :=
    (Grade.heatBarrier_jet hb).mono <| by
      rw [show barrierRate a T - rate (2*(2*a)) = 2*(T+1) by unfold barrierRate; ring]
      exact le_mul_of_one_le_right (by positivity)
        ((radialWeight_one q hb x).trans (heatBarrier_ge q (barrierRate_nn ha hT) ht.1 x))
  refine (((Grade.clock ht hr hc hx).mul (inv_pos.mpr d).le).add (g.mul (by positivity))).mono ?_
  field_simp
  linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.1.le hd 2) (add_nonneg hT zero_le_one)]

lemma absorb_timeBarrier {P : k.Plane → ℝ} (v : GrowthWeight a P)
    (ht : t ∈ Icc 0 T) (hd : 0 < δ) (q : k.Plane) (j : ℝ) :
    P x ^ 2 * (|j| + δ) ≤
      P q ^ 2 * Real.exp a ^ 2 * chime q a T δ j t x := by
  refine (mul_le_mul_of_nonneg_right (v.square q x) (by positivity)).trans ?_
  rw [mul_assoc (_ * _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  let E := halo q (2*a) x
  have hp : 1 ≤ E := radialWeight_one q (by linarith [v.nn]) x
  calc
    _ ≤ δ⁻¹ * j^2 + 2*δ * E^2 := by
      change E * _ ≤ _
      have h : E ≤ E^2 := by nlinarith
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg δ), sq_abs j,
        sq_nonneg (δ*E - |j|), sq_nonneg j, sq_nonneg (δ*E)]
    _ ≤ _ := by
      unfold E chime
      rw [radialWeight_mul_sq]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (heatBarrier_ge q (barrierRate_nn v.nn (ht.1.trans ht.2)) ht.1 x) (by positivity))

@[expose] def barrierBound (a T : ℝ) :=
  (1 + 2*Real.exp (barrierRate a T * T)) * (1 + |T|)

lemma barrierBound_pos (a T) : 0 < barrierBound a T := by unfold barrierBound; positivity

lemma barrierBound_timeBarrier (ha : 0 ≤ a) (ht : t ∈ Icc 0 T)
    (hr : r ∈ Ioc 0 1) {n : ℕ} (hn : n*r^2 ≤ T) (x : k.Plane) :
    ∃ δ, r ≤ δ ∧
      chime x a T δ (t-n*dial k r) t x ≤ barrierBound a T * (r + |t-n*r^2/4|) := by
  let j := t - n*dial k r
  let d := r + |j|
  have h := hr.1
  have hT := ht.1.trans ht.2
  have d0 : 0 < d := by unfold d; positivity
  refine ⟨d,le_add_of_nonneg_right (abs_nonneg _),?_⟩
  have jj : d⁻¹ * j^2 ≤ d := by
    rw [inv_mul_le_iff₀ d0, ← sq, sq_le_sq, abs_of_pos d0]
    exact le_add_of_nonneg_left h.le
  have p : plume x (2*(2*a)) 0 (barrierRate a T) t x ≤ Real.exp (barrierRate a T*T) := by
    rw [plume,radialWeight_self,mul_one,sub_zero]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (barrierRate_nn ha hT))
  refine (add_le_add jj (mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ 2*d))).trans ?_
  rw [mul_right_comm 2 d, ← one_add_mul, barrierBound, mul_assoc _ (1+|T|)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e : |n*r^2/4 - n*dial k r| ≤ T*r/4 := by
    rw [abs_sub_comm,mul_div_assoc,← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (radialScale_err hr k) (Nat.cast_nonneg _)).trans
      (by linarith [mul_le_mul_of_nonneg_right hn h.le])
  rw [abs_of_nonneg hT]
  unfold d j
  linarith [abs_sub_le t (n*r^2/4) (n*dial k r), mul_nonneg hT h.le,
    mul_nonneg hT (abs_nonneg (t-n*r^2/4))]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
