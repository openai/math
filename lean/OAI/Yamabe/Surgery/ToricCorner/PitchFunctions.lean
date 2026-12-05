module

public import OAI.Yamabe.Surgery.ToricCorner.SmoothHinge
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

namespace OAI

/-!
# A moving pause

In depth coordinates the mixed torsion of a pin may be appreciable where
the depth graph is not horizontal. Here `d` is a smooth clamped linear graph
with a moving horizontal pause at its crossing of the moving product-depth
threshold. The rounding and pause are on fixed small depth scales, independent
of the large scale parameter `R`. The derivative is uniformly bounded; the
second derivative need only be bounded by *some* constant since a log-momentum
derivative of speed gains `1/R`.
-/

noncomputable section
open scoped ContDiff
namespace Yamabe.Surgery.ToricCorner.PitchProfile

def gap : ℝ := 0.00005

lemma gap_pos : 0 < gap := by norm_num [gap]

def pause (x : ℝ) : ℝ := hinge (x - gap) - hinge (-x - gap)

def pauseV (x : ℝ) : ℝ := smoothCutoff (x - gap) + smoothCutoff (-x - gap)

lemma pause_deriv (x) : HasDerivAt pause (pauseV x) x := by
  convert! ((hasDerivAt_hinge _).comp x ((hasDerivAt_id' x).sub_const gap)).sub
    ((hasDerivAt_hinge _).comp x ((hasDerivAt_id' x).neg.sub_const gap)) using 1
  simp [pauseV]

lemma pause_smooth : ContDiff ℝ ∞ pause :=
  (hinge_smooth.comp (contDiff_id.sub contDiff_const)).sub
    (hinge_smooth.comp (contDiff_id.neg.sub contDiff_const))

lemma pause_neg (x) : pause (-x) = -pause x := by simp [pause]

lemma pause_of_nonneg {x} (hx : 0 ≤ x) : pause x = hinge (x - gap) := by
  rw [pause, hinge_zero (show -x - gap ≤ 0 by linarith [gap_pos]), sub_zero]

lemma pause_approx_nonneg {x} (hx : 0 ≤ x) :
    |pause x - x| ≤ gap + roundWidth := by
  rw [pause_of_nonneg hx]
  refine abs_le.mpr ⟨by linarith [hinge_lower (x - gap)], ?_⟩
  linarith [hinge_upper hx, hinge_mono (sub_le_self x gap_pos.le), gap_pos, roundWidth_pos]

lemma pause_approx (x) : |pause x - x| ≤ gap + roundWidth := by
  rcases le_total 0 x with hx | hx
  · exact pause_approx_nonneg hx
  · simpa only [pause_neg, neg_sub_neg, abs_sub_comm x] using
      pause_approx_nonneg (neg_nonneg.mpr hx)

lemma pauseV_lower (x) : 0 ≤ pauseV x := add_nonneg (smoothCutoff_lower _) (smoothCutoff_lower _)

lemma pauseV_upper (x) : pauseV x ≤ 1 := by
  unfold pauseV
  rcases le_total 0 x with hx | hx
  · rw [smoothCutoff_zero (show -x - gap ≤ 0 by linarith [gap_pos]), add_zero]
    exact smoothCutoff_upper _
  · rw [smoothCutoff_zero (show x - gap ≤ 0 by linarith [gap_pos]), zero_add]
    exact smoothCutoff_upper _

lemma pauseV_zero {x} (hx : |x| ≤ gap) : pauseV x = 0 := by
  rw [pauseV, smoothCutoff_zero (sub_nonpos.mpr ((le_abs_self x).trans hx)),
    smoothCutoff_zero (sub_nonpos.mpr ((neg_le_abs x).trans hx)), add_zero]

lemma pauseV_deriv (x) : HasDerivAt pauseV
    (deriv smoothCutoff (x - gap) - deriv smoothCutoff (-x - gap)) x := by
  have ht := smoothCutoff_smooth.differentiable (by simp)
  convert! ((ht _).hasDerivAt.comp x ((hasDerivAt_id' x).sub_const gap)).add
    ((ht _).hasDerivAt.comp x ((hasDerivAt_id' x).neg.sub_const gap)) using 1
  simp [sub_eq_add_neg]

/-- Depth endpoints and start depth. -/
public structure ProfileEndpoints where
  a : ℝ
  c : ℝ
  ac : a ≤ c
  start : ℝ

namespace ProfileEndpoints
variable (r : ProfileEndpoints)

/-- Would-be crossing time on the unclamped line. -/
def crossing (D : ℝ) : ℝ := (D - r.a + 4 * r.start) / 5

/-- Height before clamping. -/
def free (D t : ℝ) : ℝ :=
  D - r.crossing D + 4 * pause (t - r.crossing D)

def freeV (D t : ℝ) : ℝ := 4 * pauseV (t - r.crossing D)

/-- Depth of the pin at transverse depth `t`. -/
public def d (D t : ℝ) : ℝ :=
  r.a + (hinge (r.free D t - r.a) - hinge (r.free D t - r.c))

def factor (D t : ℝ) : ℝ :=
  smoothCutoff (r.free D t - r.a) - smoothCutoff (r.free D t - r.c)

/-- Depth speed. -/
public def v (D t : ℝ) : ℝ := r.factor D t * r.freeV D t

lemma free_deriv (D t) : HasDerivAt (r.free D) (r.freeV D t) t := by
  convert! (((pause_deriv _).comp t
    ((hasDerivAt_id' t).sub_const (r.crossing D))).const_mul 4).const_add
    (D - r.crossing D) using 1
  simp [freeV]

lemma crossing_smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => r.crossing z.1) :=
  ((contDiff_fst.sub contDiff_const).add contDiff_const).div_const _

lemma free_smooth : ContDiff ℝ ∞ (fun z : ℝ × ℝ => r.free z.1 z.2) :=
  (contDiff_fst.sub r.crossing_smooth).add
    (contDiff_const.mul (pause_smooth.comp (contDiff_snd.sub r.crossing_smooth)))

public lemma d_smooth : ContDiff ℝ ∞ (Function.uncurry r.d) :=
  contDiff_const.add ((hinge_smooth.comp (r.free_smooth.sub contDiff_const)).sub
    (hinge_smooth.comp (r.free_smooth.sub contDiff_const)))

public lemma v_smooth : ContDiff ℝ ∞ (Function.uncurry r.v) := by
  have hp : ContDiff ℝ ∞ pauseV :=
    (smoothCutoff_smooth.comp (contDiff_id.sub contDiff_const)).add
      (smoothCutoff_smooth.comp (contDiff_id.neg.sub contDiff_const))
  exact ((smoothCutoff_smooth.comp (r.free_smooth.sub contDiff_const)).sub
    (smoothCutoff_smooth.comp (r.free_smooth.sub contDiff_const))).mul
    (contDiff_const.mul (hp.comp (contDiff_snd.sub r.crossing_smooth)))

public lemma d_deriv (D t) : HasDerivAt (r.d D) (r.v D t) t := by
  rw [v, factor, sub_mul]
  exact (((hasDerivAt_hinge _).comp t ((r.free_deriv D t).sub_const r.a)).sub
    ((hasDerivAt_hinge _).comp t ((r.free_deriv D t).sub_const r.c))).const_add r.a

lemma factor_lower (D t) : 0 ≤ r.factor D t :=
  sub_nonneg.mpr (smoothCutoff_mono (sub_le_sub_left r.ac _))

lemma factor_upper (D t) : r.factor D t ≤ 1 :=
  (sub_le_self _ (smoothCutoff_lower _)).trans (smoothCutoff_upper _)

lemma freeV_lower (D t) : 0 ≤ r.freeV D t :=
  mul_nonneg (by norm_num) (pauseV_lower _)

lemma freeV_upper (D t) : r.freeV D t ≤ 4 :=
  mul_le_of_le_one_right (by norm_num) (pauseV_upper _)

public lemma v_lower (D t) : 0 ≤ r.v D t :=
  mul_nonneg (r.factor_lower D t) (r.freeV_lower D t)

public lemma v_upper (D t) : r.v D t ≤ 4 :=
  (mul_le_of_le_one_left (r.freeV_lower D t) (r.factor_upper D t)).trans (r.freeV_upper D t)

lemma freeV_deriv_bound (D t) (C : ℝ) (ht : ∀ z, |deriv smoothCutoff z| ≤ C) :
    ∃ z, HasDerivAt (r.freeV D) z t ∧ |z| ≤ 4 * (C + C) := by
  refine ⟨_, ((pauseV_deriv _).comp t
    ((hasDerivAt_id' t).sub_const (r.crossing D))).const_mul 4, ?_⟩
  rw [mul_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans (add_le_add (ht _) (ht _))) (by norm_num)

lemma factor_deriv_bound (D t) (C : ℝ) (hC : 0 ≤ C) (ht : ∀ z, |deriv smoothCutoff z| ≤ C) :
    ∃ z, HasDerivAt (r.factor D) z t ∧ |z| ≤ (C + C) * 4 := by
  have h (b) := ((smoothCutoff_smooth.differentiable (by simp) _).hasDerivAt).comp t
    ((r.free_deriv D t).sub_const b)
  refine ⟨_, (h r.a).sub (h r.c), ?_⟩
  rw [← sub_mul, abs_mul, abs_of_nonneg (r.freeV_lower D t)]
  exact mul_le_mul ((abs_sub _ _).trans (add_le_add (ht _) (ht _)))
    (r.freeV_upper D t) (r.freeV_lower D t) (add_nonneg hC hC)

public lemma acceleration_bound :
    ∃ K : ℝ, ∀ (s : ProfileEndpoints) D t, ∃ z, HasDerivAt (s.v D) z t ∧ |z| ≤ K := by
  obtain ⟨C, hC, ht⟩ := smoothCutoff_deriv_bound
  refine ⟨(C + C) * 4 * 4 + 1 * (4 * (C + C)), fun s D t ↦ ?_⟩
  obtain ⟨x, hx, hx'⟩ := s.factor_deriv_bound D t C hC.le ht
  obtain ⟨y, hy, hy'⟩ := s.freeV_deriv_bound D t C ht
  refine ⟨_, hx.mul hy, (abs_add_le _ _).trans ?_⟩
  rw [abs_mul, abs_mul, abs_of_nonneg (s.freeV_lower D t), abs_of_nonneg (s.factor_lower D t)]
  exact add_le_add
    (mul_le_mul hx' (s.freeV_upper D t) (s.freeV_lower D t) (by positivity))
    (mul_le_mul (s.factor_upper D t) hy' (abs_nonneg _) zero_le_one)

public lemma d_lower (D t) : r.a ≤ r.d D t :=
  le_add_of_nonneg_right (sub_nonneg.mpr (hinge_mono (sub_le_sub_left r.ac _)))

public lemma d_upper (D t) : r.d D t ≤ r.c := by
  have h := hinge_sub_upper (sub_le_sub_left r.ac (r.free D t))
  unfold d
  linarith

lemma free_approx (D t) :
    |r.free D t - (r.a + 4 * (t - r.start))| ≤ 0.00021 := by
  have h := abs_le.mp (pause_approx (t - r.crossing D))
  have hc : D - r.crossing D = r.a + 4 * (r.crossing D - r.start) := by
    unfold crossing
    ring
  unfold gap roundWidth at h
  rw [free, abs_le]
  constructor <;> linarith

lemma clamp_left {D t} (h : r.free D t ≤ r.a) : r.d D t = r.a ∧ r.v D t = 0 := by
  have ha := sub_nonpos.mpr h
  have hc := sub_nonpos.mpr (h.trans r.ac)
  simp [d, v, factor, hinge_zero ha, hinge_zero hc, smoothCutoff_zero ha, smoothCutoff_zero hc]

lemma clamp_right {D t} (h : r.c + roundWidth ≤ r.free D t) :
    r.d D t = r.c ∧ r.v D t = 0 := by
  have hc : roundWidth ≤ r.free D t - r.c := by linarith
  have ha := sub_le_sub_left r.ac (r.free D t)
  constructor
  · rw [d, hinge_sub_tail hc ha]; ring
  · rw [v, factor, smoothCutoff_one hc, smoothCutoff_one (hc.trans ha), sub_self, zero_mul]

public lemma left (D) {t} (ht : t ≤ r.start - 0.0001) :
    r.d D t = r.a ∧ r.v D t = 0 :=
  r.clamp_left (by linarith [(abs_le.mp (r.free_approx D t)).2])

public lemma right (D) {t} (ht : r.c + 0.0003 ≤ r.a + 4 * (t - r.start)) :
    r.d D t = r.c ∧ r.v D t = 0 :=
  r.clamp_right (by unfold roundWidth; linarith [(abs_le.mp (r.free_approx D t)).1])

lemma middle_lower {D t} (h : r.free D t ≤ r.c + roundWidth) :
    r.free D t - 2 * roundWidth ≤ r.d D t := by
  have hc : hinge (r.free D t - r.c) ≤ roundWidth :=
    (hinge_mono (show r.free D t - r.c ≤ roundWidth by linarith)).trans
      (hinge_upper roundWidth_pos.le)
  unfold d
  linarith [hinge_lower (r.free D t - r.a)]

lemma middle_upper {D t} (h : r.a ≤ r.free D t) : r.d D t ≤ r.free D t := by
  unfold d
  linarith [hinge_upper (sub_nonneg.mpr h), hinge_nonneg (r.free D t - r.c)]

public lemma ramp_lower (D t) :
    min r.c (r.a + 4 * (t - r.start) - 0.0003) ≤ r.d D t := by
  rcases le_total (r.c + roundWidth) (r.free D t) with h | h
  · exact (min_le_left _ _).trans (r.clamp_right h).1.ge
  · refine (min_le_right _ _).trans (le_trans ?_ (r.middle_lower h))
    unfold roundWidth
    linarith [(abs_le.mp (r.free_approx D t)).1]

public lemma slack {D t} (hv : r.v D t ≠ 0) :
    t + r.d D t ≤ D - 0.00001 ∨ D + 0.00001 ≤ t + r.d D t := by
  have far : ¬ |t - r.crossing D| ≤ gap := by
    intro h
    exact hv (by rw [v, freeV, pauseV_zero h, mul_zero, mul_zero])
  have hp := abs_le.mp (pause_approx (t - r.crossing D))
  unfold gap roundWidth at hp
  rcases not_and_or.mp (mt abs_le.mpr far) with hx | hx
  · left
    have ha : r.a < r.free D t := lt_of_not_ge fun h ↦ hv (r.clamp_left h).2
    have hd := r.middle_upper ha.le
    unfold free at hd
    unfold gap at hx
    linarith
  · right
    have hc : r.free D t < r.c + roundWidth :=
      lt_of_not_ge fun h ↦ hv (r.clamp_right h).2
    have hd := r.middle_lower hc.le
    unfold free roundWidth at hd
    unfold gap at hx
    linarith

lemma pause_tail {x} (hx : 1 ≤ x) :
    pause x = x - gap - roundWidth + hinge roundWidth := by
  have h : roundWidth ≤ x - gap := by unfold roundWidth gap; linarith
  rw [pause_of_nonneg (by linarith : 0 ≤ x)]
  linarith [hinge_sub_tail le_rfl h]

public lemma d_left {D D' t}
    (h : D ≤ 5 * (t - 1) + r.a - 4 * r.start)
    (h' : D' ≤ 5 * (t - 1) + r.a - 4 * r.start) :
    r.d D t = r.d D' t := by
  have hf : r.free D t = r.free D' t := by
    unfold free crossing
    rw [pause_tail (by linarith), pause_tail (by linarith)]
    ring
  rw [d, d, hf]

lemma pause_negative_tail {x} (hx : x ≤ -1) :
    pause x = x + gap + roundWidth - hinge roundWidth := by
  have h := pause_tail (show 1 ≤ -x by linarith)
  rw [pause_neg] at h
  linarith

public lemma d_right {D D' t}
    (h : 5 * (t + 1) + r.a - 4 * r.start ≤ D)
    (h' : 5 * (t + 1) + r.a - 4 * r.start ≤ D') :
    r.d D t = r.d D' t := by
  have hf : r.free D t = r.free D' t := by
    unfold free crossing
    rw [pause_negative_tail (by linarith), pause_negative_tail (by linarith)]
    ring
  rw [d, d, hf]

end ProfileEndpoints
end Yamabe.Surgery.ToricCorner.PitchProfile

end

end OAI
