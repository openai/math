module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Blur
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Gaussian
public import OAI.NumberTheory.Langlands.LatticeModifications.Crop.Assay
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Polar projection inequalities

Numeric half of the solution to the pole problem. In particular
even if the auxiliary wind speed is unbounded compared to *all*
our other parameters, the matched accuracy in metric and Busemann
lets us absorb the cost of projecting.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crop

open Probability.Langlands

open _root_.Filter Rack Real

/-- How extreme to go in the pole direction, in SD units. -/
def latitude (m : Micro) (v : ℝ) := m.M^130 * √v

/-- Deterministic drift (unsigned) induced by such conditioning. -/
def drift (m : Micro) (v : ℝ) := m.M^130 * v

variable {X : Type} [MetricSpace X] [Zero X] {Y : Type} [Lattice Y] [Ranked Y] [BT Y]
  [MetricSpace Y]

structure Pole (m : Micro) (w : RayBeam X) (s : Side) (f : X → Y) : Prop where
  cost (x y) (b) :
    gap (f x) (shift (f y) b) * Normal.tail (latitude m w.variance) ≤
      price (dist x y) b
  polar {t} : 0 ≤ t →
    s.LE (f (w.point t)) (shift (f 0) (-s.orient (drift m w.variance) * t))
  bends (x y) {r} : r ∈ Set.Icc 0 1 →
    s.LE (f (interp x y r)) (interp (f x) (f y) r)

variable [CAT0 X] [CompleteSpace X] {m : Micro} {w : RayBeam X}

lemma Matched.symmetry {x y : X} {a d} (h : Matched w a d x y) : Matched w a d y x :=
  ⟨by rw [dist_comm]; exact h.sq,
   by rw [Tits.busemann_comm, abs_neg]; exact h.buse⟩

private lemma matched_price (hm : Massive m) {t} (ht : 0 < t) {x y : X}
    (h : Matched w 1 (tolerance m * t) x y) :
    price (dist x (w.dir.ray y t)) (drift m w.variance * t + microstep m * t) ≤
      reserve m * (microstep m * t) * Normal.tail (latitude m w.variance) := by
  let r := m.M^130 / t
  let E := (tolerance m * t)^2 + 2*t*(tolerance m*t)
  have he : dist x (w.dir.ray y t) ^ 2 ≤ E + t^2 * w.variance := by
    rw [dist_comm]
    apply (Tits.dist_ray_sq_le _ _ _ ht.le).trans
    rw [w.speed]
    have hd := h.symmetry.sq
    have hb := (abs_le.mp h.symmetry.buse).2
    rw [one_mul] at hd hb
    unfold E
    gcongr
  have hr : 0 < r := by unfold r; positivity
  refine (price_tangent (k := latitude m w.variance) (A := m.M^4) dist_nonneg hr
    (by positivity) ?_).trans ?_
  · apply le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left he (by positivity)) _)
    have q : r^2/2 * E + m.M^4 ≤ r * (microstep m * t) := by
      growth unfold [tolerance,microstep] [hm,ht]
    rw [latitude, mul_pow, sq_sqrt w.variance_nonneg]
    have e : r * t = m.M^130 := div_mul_cancel₀ _ ht.ne'
    rw [drift, ← e]
    linarith
  · rw [mul_comm (reserve m)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by growth unfold [microstep] [hm,ht]) (exp_pos _).le) (Normal.tail_pos _).le

variable {s : Side} {f : X → Y}

omit [CAT0 X] [CompleteSpace X] in
private lemma Pole.zero_strike (k : Pole m w s f) (x y : X) :
    s.gap (f x) (f y) ≤ dist x y * Normal.call 0 / Normal.tail (latitude m w.variance) := by
  apply (le_div_iff₀ (Normal.tail_pos _)).mpr
  convert_to! _ ≤ price (dist x y) 0
  · simpa [price, callPayoff] using (Normal.gaussian_sq_call (s := dist x y) dist_nonneg 0).symm
  cases s
  · simpa using k.cost x y 0
  · rw [dist_comm]
    simpa using k.cost y x 0

private lemma Pole.far (k : Pole m w s f) (x : X) :
    ∃ C, ∀ t, 0 ≤ t →
      s.gap (f (w.dir.ray x t)) (shift (f x) (-s.orient (drift m w.variance) * t)) ≤ C := by
  refine ⟨dist x 0 * Normal.call 0 / Normal.tail (latitude m w.variance)
    + s.gap (f 0) (f x), fun t ht => ?_⟩
  have h : s.gap (f (w.dir.ray x t)) (f (w.point t)) ≤
      dist x 0 * Normal.call 0 / Normal.tail (latitude m w.variance) := by
    refine (k.zero_strike ..).trans ?_
    have hc := Normal.call_pos 0
    have hp := Normal.tail_pos (latitude m w.variance)
    gcongr
    exact le_of_sq_le_sq (w.error_le x ht) dist_nonneg
  have g := k.polar ht
  cases s
  · exact (gap_triangle _ (f (w.point t)) _).trans (add_le_add h
      ((gap_mono_left g _).trans (gap_shift_shift ..).le))
  · rw [add_comm]
    exact (gap_triangle _ (f (w.point t)) _).trans (add_le_add
      ((gap_anti_right g _).trans (gap_shift_shift ..).le) h)

variable [BTMetric Y] [BT.Flat Y]

lemma Pole.heat_bound (k : Pole m w s f) (x : X) {t} (ht : 0 ≤ t) :
    s.LE (f (w.dir.ray x t)) (shift (f x) (-s.orient (drift m w.variance) * t)) := by
  suffices s.gap (f (w.dir.ray x t)) (shift (f x) (-s.orient (drift m w.variance) * t)) ≤ 0 by
    cases s <;> exact gap_nonpos.mp this
  obtain ⟨C, hc⟩ := k.far x
  have l : Tendsto (fun u => (t / u) * C) atTop (nhds 0) := by
    simpa using ((tendsto_const_nhds (x := t)).div_atTop tendsto_id).mul_const C
  apply ge_of_tendsto l
  filter_upwards [eventually_gt_atTop t] with u hu
  have pu : 0 < u := ht.trans_lt hu
  have r : t/u ∈ Set.Icc 0 1 := ⟨div_nonneg ht pu.le, (div_le_one pu).mpr hu.le⟩
  have := BT.cat Y
  have e (d) : interp (f x) (shift (f x) (d*u)) (t/u) = shift (f x) (d*t) := by
    simpa [show t/u*(d*u) = d*t by field_simp] using
      BT.interp_shift_shift (f x) (f x) r.1 r.2 0 (d*u)
  rw [← w.dir.interp_ray_div x ht hu.le, ← e]
  have a := k.bends x (w.dir.ray x u) r
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc u pu.le) r.1)
  cases s
  · exact (gap_mono_left a _).trans ((gap_interp _ _ _ _ r).trans (by simp))
  · exact (gap_anti_right a _).trans ((gap_interp _ _ _ _ r).trans (by simp))

omit [BTMetric Y] [BT.Flat Y] in
private lemma Pole.deep (k : Pole m w s f) (hm : Massive m)
    {t} (ht : 0 < t) {x y : X} (h : Matched w 1 (tolerance m * t) x y) :
    s.gap (shift (shift (f x) (-s.orient (drift m w.variance) * t))
      (-s.orient (microstep m * t))) (f (w.dir.ray y t)) ≤
      reserve m * (microstep m * t) := by
  refine le_of_mul_le_mul_right (le_trans ?_ (matched_price hm ht h)) (Normal.tail_pos _)
  rw [shift_shift]
  cases s
  · rw [Side.pos_gap, gap_shift_left, neg_add]
    simp only [Side.pos_orient, neg_mul, neg_neg]
    exact k.cost ..
  · rw [Side.neg_gap, dist_comm]
    simp only [Side.neg_orient, neg_neg]
    exact k.cost ..

private lemma Pole.deep' (k : Pole m w s f) (hm : Massive m)
    {t} (ht : 0 < t) {x y : X} (h : Matched w 1 (tolerance m * t) x y) :
    s.gap (shift (f x) (-s.orient (microstep m * t))) (f y) ≤
      reserve m * (microstep m * t) := by
  refine le_trans ?_ (k.deep hm ht h)
  rw [shift_shift, add_comm, ← shift_shift]
  have b := k.heat_bound y ht.le
  cases s
  · exact (gap_shift_shift ..).symm.le.trans (gap_anti_right b _)
  · exact (gap_shift_shift ..).symm.le.trans (gap_mono_left b _)

lemma Pole.blur (k : Pole m w s f) (hm : Massive m)
    {t} (ht : 0 ≤ t) {x y : X} (h : Matched w 1 (tolerance m * t) x y) :
    Blur (reserve m) (microstep m * t) (f x) (f y) := by
  rcases ht.eq_or_lt with rfl|ht
  · have : x = y := by
      apply dist_eq_zero.mp
      nlinarith [h.sq]
    rw [this, mul_zero]
    exact .refl ..
  have a := k.deep' hm ht h
  have b := k.deep' hm ht h.symmetry
  cases s
  · constructor <;> rw [gap_shift_right]
    · exact a
    · exact b
  · simp only [Side.neg_gap, Side.neg_orient, neg_neg] at a b
    exact ⟨b,a⟩

lemma Pole.heat (k : Pole m w s f) (hm : Massive m) (x : X) {t} (ht : 0 < t) :
    Blur (reserve m) (microstep m * t)
      (shift (f x) (-s.orient (drift m w.variance) * t))
      (f (w.dir.ray x t)) := by
  have h : Matched w 1 (tolerance m * t) x x := by
    constructor
    · rw [dist_self]
      nlinarith
    · rw [Tits.busemann_self, abs_zero]
      unfold tolerance
      positivity
  have a := k.deep hm ht h
  have b := k.heat_bound x ht.le
  have hd : 0 ≤ microstep m * t := by positivity
  cases s
  · exact ⟨by rw [gap_shift_right]; exact a,
      (gap_nonpos.mpr (b.trans (le_shift _ hd))).trans (by positivity)⟩
  · exact ⟨(gap_nonpos.mpr (b.trans (le_shift _ hd))).trans (by positivity),
      by simpa only [Side.neg_gap, Side.neg_orient, neg_neg] using a⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Crop
