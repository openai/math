/-
This extends the cusp comparison argument for thermal activation in
*Arithmetic estimates* §F and *p-adic Schanuel* appendix.
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.LatticeCost
import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.InnerEstimate

/-! # Using the Lakers -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena Filter
open scoped unitInterval NNReal Topology

namespace CuspComparison
open scoped OAI.NumberTheory.Transcendence.Schanuel Classical
open StateSpace ThetaGates OAI.NumberTheory.Transcendence.MixedTate.Interpolation MeasureTheory
open OAI.Analysis.Harmonic (circleMeasure)
open scoped OAI.Analysis.Harmonic

open Metric

/-- The pricing trial may have an exceptional event at this stage.
In this way the ordinary bounded-disk pricing can be used even for
the genuine knots. -/
lemma LatticeReading.trial {ι : Type} [Fintype ι] {x : ι → ℂ}
    {j : Circle → ι → Plane ℤ} {k C ε : ℝ}
    (h : LatticeReading k C x j) (hk : 1 ≤ k) (he : 0 < ε) :
    Trial k C ε x (heads j) := by
  obtain ⟨hj,-,f,b,hol,cen,tr,near,-,-,cost⟩ := h
  obtain ⟨r,hr,risk⟩ := (climbs.and
    (inner_good hol.continuousOn tr (sub_pos.mpr (lake_margin hk)) he)).exists
  let g (z : ℂ) := f (r * z)
  let edge (ζ : Circle) := g ζ
  have hg : DifferentiableOn ℂ g (closedBall 0 1) := hol.comp (by fun_prop) (rings hr)
  have c : Continuous edge := on_ring hol.continuousOn hr
  let hit := {ζ | dist (edge ζ) (heads j ζ) ≤ Real.exp (-k)}
  refine ⟨g, edge, hit, by simpa [g], hg.mono ball_subset_closedBall, ⟨?_,?_⟩,
    ?_, ?_, (measureReal_mono ?_).trans risk.le,
    fun ζ h i => (dist_le_pi_dist _ _ i).trans h⟩
  -- Trace as in ThetaGates.Tide (solves_fill).
  · exact ((isCompact_closedBall ..).image_of_continuousOn hg.continuousOn).isBounded.subset
      (Set.image_mono ball_subset_closedBall)
  · exact .of_forall fun ζ =>
      ((hg.continuousOn _ (sphere_subset_closedBall ζ.prop)).mono
        ball_subset_closedBall).tendsto.comp (approaches ζ)
  · exact fun i => Budget.of_integral
      (ci (((continuous_apply i).comp c).norm.pow 2)) (cost r hr i)
  · have m : Measurable (heads j) :=
      (measurable_of_countable (fun (kn : ι → Plane ℤ) i => knotPoint UpperHalfPlane.I 0 (kn i))).comp hj
    exact measurableSet_le (c.measurable.dist m) measurable_const
  · intro ζ miss
    change ¬ dist (edge ζ) (heads j ζ) ≤ Real.exp (-k) at miss
    have last : dist (b ζ) (heads j ζ) ≤ holeRadius 2 k :=
      (dist_pi_le_iff (Real.exp_pos _).le).mpr (near ζ)
    exact sub_le_iff_le_add.mpr ((le_of_not_ge miss).trans
      ((dist_triangle (edge ζ) (b ζ) (heads j ζ)).trans (add_le_add le_rfl last)))

end CuspComparison
end OAI.NumberTheory.Transcendence.PeriodBounds
