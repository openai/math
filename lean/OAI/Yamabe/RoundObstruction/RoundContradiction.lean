module

public import OAI.Yamabe.RoundObstruction.DegreeTwo
public import OAI.Yamabe.RoundSphere.Spherical
import OAI.Yamabe.Continuation.PathComparison
import OAI.Yamabe.RoundSphere.RoundExistence
import OAI.Yamabe.RoundSphere.Curvature
import OAI.Yamabe.RoundObstruction.MetricDeformation
import OAI.Yamabe.Monopole.SpinorBounds
import OAI.Yamabe.Clutching.ChargeSplitting
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Monopole.Background
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Manifolds.Bundle.Basic

namespace OAI

/-!
# Comparison with the round metric

A diffeomorphism to the standard sphere would give a deformation to the
ordinary round equation. Nonnegative scalar curvature and the charge
bound rule out solutions there. Continuation forces the original count
to be zero, contradicting absolute degree two.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.RoundObstruction

open Yamabe.Manifolds Yamabe.Monopole Yamabe.RoundSphere Yamabe.Clutching Set
open scoped Yamabe.NormedInstances

venue X (Rn 4)
variable [CompactSpace X] [ConnectedSpace X] [Boundaryless X]
variable {o : Orientation X} {P : Bundle X SO4} {q : Equation X}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [ConnectedSpace X] in
/-- Over an entire interpolation, solution spinors have a uniform bound at local maxima. -/
private theorem maxBound
    {f : ℝ → Equation X}
    (hP : P.Regular ⊤) (hf : Equation.RegularFamily P f)
    (hc : ∃ C : ℝ, 1 ≤ C ∧ ∀ t x, (f t).Coercive C x)
    (range : ∀ t : ℝ, ∃ s ∈ Icc (0 : ℝ) 1, f t = f s) :
    Continuation.UniformMaximumBound P f := by
  obtain ⟨A, hA, hspin⟩ := hf.exists_spinControl hP
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
  obtain ⟨C, hC, hquartic⟩ := hc
  let D := max A C
  have hD : 1 ≤ D := hA.trans (le_max_left _ _)
  have hctrl (t : ℝ) (x : X) : (f t).ControlAt P D x := by
    obtain ⟨s, hs, hts⟩ := range t
    rw [hts]
    exact ⟨(hspin s hs x).mono (le_max_left _ _),
      (hquartic s x).mono hC (le_max_right _ _)⟩
  refine ⟨Equation.maxBound D, ?_⟩
  intro t B z hB rot hz x eqn hm
  subst P
  have hz' : B.SmoothConfigAt 2 z x := Bundle.SmoothConfigWithin.of_le (hz x) le_top
  exact Equation.bound_at_max hB (hf.apply t hP) hz' eqn hD (hctrl t x) (Boundaryless.inside x) hm

omit [ConnectedSpace X] in
/-- The ordinary round endpoint has no solution even at lower charge. -/
private theorem no_round_solutions (r : RoundGeometry P) (ho : r.solderForm.orient = o)
    (B : Bundle X SpinGaugeGroup) (hB : B.Regular ⊤) (rot : B.rotationBundle = P) (hk : charge o B.adjointGaugeBundle ≤ target)
    (z : Configuration X) (hz : B.SmoothConfig ⊤ z) :
    (Equation.ordinary P r.solderForm).operator B z ≠ 0 := by
  subst P
  subst o
  intro hsol
  have hz' : B.SmoothConfig 2 z := fun x ↦ Bundle.SmoothConfigWithin.of_le (hz x) le_top
  have pos (x : X) : 0 ≤ r.g.scalar x := (r.scalar x).symm ▸ by norm_num
  have hF := (Equation.vanish_of_scalar_nonneg hB (Equation.good_ordinary r.smoothBundle r.smoothSolder)
    rfl (fun _ => rfl) pos hz' hsol).2
  change r.solderForm.sd (B.adjointGaugeBundle.curvature z.A) = 0 at hF
  have adjgood : B.adjointGaugeBundle.Regular ⊤ := hB.push SpinGaugeGroup.adj
  apply (negative_of_le_target hk 0).not_ge
  refine charge_nonneg_of_Fplus_zero r.smoothBundle r.smoothSolder adjgood hz'.A ?_
  rw [hF]
  intro x
  exact map_zero _

public theorem not_degreeTwoEndpoint_of_diffeomorphicSphere (hs : DiffeomorphicSphere X) :
    ¬ DegreeTwoEndpoint o P q := by
  intro w
  -- Choose a round endpoint and an interpolation.
  have hsolder : P.SmoothSolder ⊤ q.solderForm := fun x => w.regularEquation.solder x (mem_univ x)
  obtain ⟨r, hθ⟩ := hs.roundGeometry w.regularBundle hsolder
  have hg : r.g.SmoothMetric ⊤ := (Equation.good_ordinary r.smoothBundle r.smoothSolder).metric r.smoothBundle
  obtain ⟨f, hf, h0, h1, hori, hc⟩ := Deformation.exists_deformation w.regularBundle w.regularEquation w.coercive hg
  rw [hθ] at h1
  have h01 : f 1 = Equation.ordinary P r.solderForm := h1 1 le_rfl
  have ho (t) := (hori t).trans w.orientation
  have hor : r.solderForm.orient = o := by
    have h := ho 1
    rw [h01] at h
    exact h
  have hm : Continuation.UniformMaximumBound P f := by
    refine maxBound w.regularBundle hf hc ?_
    intro t
    rcases le_total t 0 with ht | ht
    · exact ⟨0, left_mem_Icc.mpr zero_le_one, (h0 t ht).trans (h0 0 le_rfl).symm⟩
    rcases le_total t 1 with hu | hu
    · exact ⟨t, ⟨ht, hu⟩, rfl⟩
    exact ⟨1, right_mem_Icc.mpr zero_le_one, (h1 t hu).trans h01.symm⟩
  -- With the max bound available, comparison applies.
  have w' : DegreeTwoEndpoint o P (f 0) := (h0 0 le_rfl).symm ▸ w
  obtain ⟨B, hB, rot, k, isolatedSolutionLocus, integ, count⟩ := w'.degreeTwo
  have zero : Fredholm.count (f 0) B univ (fun _ => True) = 0 := by
    refine Continuation.count_zero r hor f hf ho hm w'.noLowerSolutions ?_ B hB rot k isolatedSolutionLocus integ
    rw [h01]
    exact no_round_solutions r hor
  exact (by decide : (2 : ℕ) ≠ 0) (count.symm.trans zero)

end Yamabe.RoundObstruction

end OAI
