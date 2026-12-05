module

public import OAI.Yamabe.Surgery.ToricCorner.PitchBase
public import OAI.Yamabe.Surgery.ToricCorner.Pitch

namespace OAI

/-!
# Scheduling the toric ramps through the homotopy

Each corner has two seam ramps, indexed by its rays. The bounds below record the
spacing information including mandated separation of the mixed-torsion
region from the moving depth threshold `D`. Coordinates `y` are transverse
cusp momenta; pitches `w D y` are smooth on all of ℝ for convenience in
extension through shear maps near edge squares.

This follows the companion paper’s use of pins with transverse,
logarithmically scheduled widths, but the schedules themselves are different.
Here the width only decreases going deeper (positive transverse momentum
decreasing), eventually reaching the central scale, approximately depth `S`.
Ordinary ramps are set up to start near transverse depth 1; throughout
the changing region the width stays much narrower than the transverse scale,
as needed for small relative shears. A
special (unsheared) ramp waits until transverse depth just past `.6*S`
(to leave band room); it can be wider than the transverse scale, and this
is paired with deep pace on the other ray.

In depth-depth coordinates (transverse depth `t`, width depth `d`), scheduling
amounts to drawing a smooth graph `d(t)` of bounded nonnegative slope, between
prescribed eventually constant ends. Crucially the graph is *horizontal* in
the strip `|t+d-D| < .00001` so that a speed alarm always has product-depth
slack. It moves smoothly with `D`. See Graph for the elementary construction.
Choose transfers this to momentum coordinates and proves existence.
Rectangle packages scale comparisons at alarms in a form for localization.
-/

public noncomputable section
open scoped ContDiff
namespace Yamabe.Surgery.ToricCorner

structure PitchConditions (S R : ℝ) (b : Bend) (p : PitchClass) (w : ℝ → ℝ → ℝ) : Prop where
  left {D D'} (h : D ≤ -(10 * S)) (h' : D' ≤ -(10 * S)) : w D = w D'
  right {D D'} (h : 10 * S ≤ D) (h' : 10 * S ≤ D') : w D = w D'
  good (D : ℝ) : ValidPitch (w D)
  smooth : ContDiff ℝ ∞ (Function.uncurry w)
  smooth_speed : ContDiff ℝ ∞ (Function.uncurry fun D => speed (w D))
  center {D y} (hy : y ≤ thin R (0.9 * S)) :
    w D y = b.scale * thin R S
  base {D y} (hy : thin R 0.995 ≤ y) :
    w D y = p.base S R
  special {D y} (hp : p = .special) (hy : thin R (0.6 * S) ≤ y) :
    w D y = thin R 1
  le (D y) : w D y ≤ thin R 1
  deep {D y} (hp : p = .deep) :
    w D y ≤ 3 * thin R S
  narrow {D y} (hp : p ≠ .special) :
    w D y ≤ thin R 0.001 * max (thin R (S - 0.01)) y
  active {D y} (hne : speed (w D) y ≠ 0) :
    thin R (0.9 * S) < y ∧ y < thin R 0.995 ∧
    (p = .special → y < thin R (0.6 * S))
  slack {D y} (hne : speed (w D) y ≠ 0) :
    thin R (D - 0.00001) ≤ y * w D y ∨ y * w D y ≤ thin R (D + 0.00001)
  max_depth {D y} (hne : speed (w D) y ≠ 0) :
    thin R (1.95 * S) ≤ y * w D y
  min_depth {D y} (hne : speed (w D) y ≠ 0) :
    y * w D y ≤ thin R 1.995

/-- Choose a schedule (available for sufficiently large scales). -/
@[expose] def seamPitch (S R : ℝ) (r : Ray) : ℝ → ℝ → ℝ :=
  Classical.epsilon (PitchConditions S R r.seam.bend r.pace)

/-- The scheduling results hold simultaneously for all seams. -/
@[expose] def TransitionConditions (S R : ℝ) : Prop :=
  ∀ r, PitchConditions S R r.seam.bend r.pace (seamPitch S R r)

open Filter Topology

lemma TransitionConditions.compact {S R} (h : TransitionConditions S R) (hS : 100 ≤ S) :
    ∃ s : Set ℝ, IsCompact s ∧ ∀ D : ℝ, ∃ D' ∈ s, ∀ᶠ t in 𝓝 D,
      ∀ r, seamPitch S R r t = seamPitch S R r (t + (D' - D)) := by
  have hab : -(11 * S) ≤ 11 * S := by linarith
  refine ⟨_, isCompact_Icc (a := -(11 * S)) (b := 11 * S), fun D ↦ ?_⟩
  rcases le_total D (-(11 * S)) with hl | hl
  · refine ⟨_, Set.left_mem_Icc.mpr hab, ?_⟩
    filter_upwards [eventually_lt_nhds (show D < D + 1 by linarith)] with t ht
    intro r
    exact (h r).left (by linarith) (by linarith)
  rcases le_total (11 * S) D with hr | hr
  · refine ⟨_, Set.right_mem_Icc.mpr hab, ?_⟩
    filter_upwards [eventually_gt_nhds (show D - 1 < D by linarith)] with t ht
    intro r
    exact (h r).right (by linarith) (by linarith)
  exact ⟨D, ⟨hl, hr⟩, Eventually.of_forall (fun t r ↦ by rw [sub_self, add_zero])⟩

end Yamabe.Surgery.ToricCorner

end

end OAI
