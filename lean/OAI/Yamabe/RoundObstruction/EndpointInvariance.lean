module

public import OAI.Yamabe.Monopole.OrdinaryEquation
public import OAI.Yamabe.RoundSphere.TopologicalSphere
public import OAI.Yamabe.RoundSphere.Spherical
public import OAI.Yamabe.RoundObstruction.CountedEndpoint
import OAI.Yamabe.Monopole.FamilyDef
import OAI.Yamabe.Continuation.MaximumBound
import OAI.Yamabe.Continuation.PathComparison
import OAI.Yamabe.RoundSphere.RoundExistence
import OAI.Yamabe.RoundSphere.Curvature
import OAI.Yamabe.RoundObstruction.PullbackDeformation
import OAI.Yamabe.Monopole.SpinorBounds
import OAI.Yamabe.RoundObstruction.DegreePullback
import OAI.Yamabe.RoundObstruction.SobolevEndpoint
import OAI.Yamabe.Clutching.ChargeSplitting
import OAI.Yamabe.Manifolds.Bundle.ConfigRegularity
import OAI.Yamabe.Monopole.Background
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Manifolds.Bundle.Basic

/-!
# Absolute degree on oriented topological four-spheres

An orientation-preserving diffeomorphism identifies the endpoint counts. A nonzero count gives an
ordinary monopole solution for every metric and rules out the standard sphere.
-/

namespace OAI

set_option maxSynthPendingDepth 8

namespace Yamabe.RoundObstruction.CountedEndpoint

open Manifolds Monopole RoundSphere Clutching Set
open scoped Yamabe.NormedInstances

venue X (Rn 4)
variable [CompactSpace X] [ConnectedSpace X] [Boundaryless X]
variable {o : Orientation X} {P : Bundle X SO4} {q : Equation X} {n : ℕ}

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [ConnectedSpace X] in
/-- Over an entire interpolation, solution spinors have a uniform bound at local maxima. -/
private theorem uniform_bound {f : ℝ → Equation X} {r : Equation X}
    (hP : P.Regular ⊤) (hf : Equation.RegularFamily P f)
    (h0 : ∀ t ≤ 0, f t = q) (h1 : ∀ t, 1 ≤ t → f t = r)
    (hc : ∃ C : ℝ, 1 ≤ C ∧ ∀ t x, (f t).Coercive C x) :
    Continuation.UniformMaximumBound P f := by
  obtain ⟨A, hA, hspin⟩ := hf.exists_spinControl hP
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
  obtain ⟨C, hC, hquartic⟩ := hc
  let D := max A C
  have hD : 1 ≤ D := hA.trans (le_max_left _ _)
  have range (t : ℝ) : ∃ s ∈ Icc (0 : ℝ) 1, f t = f s := by
    rcases le_total t 0 with ht | ht
    · exact ⟨0, left_mem_Icc.mpr zero_le_one, (h0 t ht).trans (h0 0 le_rfl).symm⟩
    rcases le_total t 1 with hu | hu
    · exact ⟨t, ⟨ht, hu⟩, rfl⟩
    exact ⟨1, right_mem_Icc.mpr zero_le_one, (h1 t hu).trans (h1 1 le_rfl).symm⟩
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

venue Y (Rn 4)
variable [CompactSpace Y] [ConnectedSpace Y] [Boundaryless Y]
variable {o' : Orientation Y} {P' : Bundle Y SO4} {q' : Equation Y} {n' : ℕ}

omit [ConnectedSpace Y] in
/-- The count is determined by the oriented diffeomorphism type. -/
public theorem count_eq_of_oriented_diffeomorphism (w : CountedEndpoint o P q n)
    (w' : CountedEndpoint o' P' q' n')
    (ht : TopologicalSphere X) (e : X ≃ₜ Y) (he : Smooth ⊤ e) (hi : Smooth ⊤ e.symm) (pos : o.PreservesOrientation o' e) :
    n = n' := by
  have hp : q.solderForm.orient.PreservesOrientation q'.solderForm.orient e := by rw [w.orientation, w'.orientation]; exact pos
  obtain ⟨a, ha, f, hf, h0, h1, ho, hc⟩ := Deformation.exists_pullback_deformation w.regularBundle w.regularBackground w.coercive
    w'.regularBundle w'.regularBackground w'.coercive he hp
  rw [w.orientation] at ho
  refine Continuation.count_equal ht w.regularBundle f hf ho (uniform_bound w.regularBundle hf h0 h1 hc) ?_ ?_
  · rw [h0 0 le_rfl]
    exact w.sobolevEndpoint
  · rw [h1 1 le_rfl]
    exact w'.sobolevEndpoint.pullback w'.regularBackground w.regularOrientation w'.regularOrientation w.regularBundle w'.regularBundle he hi pos ha

/-- With nonzero count, there is an ordinary solution for every metric,
in charge at or below the target. -/
public theorem exists_ordinary_solution (w : CountedEndpoint o P q n) (ht : TopologicalSphere X)
    (hn : n ≠ 0)
    {g : Riemannian X} (hg : g.SmoothMetric ⊤) :
    ∃ θ : Solder X E4, P.SmoothSolder ⊤ θ ∧ θ.orient = o ∧ θ.metric = g ∧
      ∃ B : Bundle X SpinGaugeGroup, B.Regular ⊤ ∧ B.rotationBundle = P ∧ charge o B.adjointGaugeBundle ≤ target ∧
        ∃ z : Configuration X, B.SmoothConfig ⊤ z ∧ (Equation.ordinary P θ).operator B z = 0 := by
  obtain ⟨f, hf, h0, h1, ho, hc⟩ := Deformation.exists_deformation w.regularBundle w.regularBackground w.coercive hg
  rw [w.orientation] at ho
  have hor : (q.solderForm.vary g).orient = o := by
    have h := ho 1
    rw [h1 1 le_rfl] at h
    exact h
  have hi (x) : (q.solderForm x).IsInvertible := (w.solder x).2.self_of_nhdsWithin (mem_insert ..)
  refine ⟨q.solderForm.vary g, fun x => (w.solder x).vary (hg x), hor,
    funext (fun x => q.solderForm.metric_vary (hi x) (hg x).isGram), ?_⟩
  rw [← h1 1 le_rfl]
  by_contra h
  -- An empty endpoint would make the comparison give n = 0.
  have w0 : CountedEndpoint o P (f 0) n := (h0 0 le_rfl).symm ▸ w
  have w1 : CountedEndpoint o P (f 1) 0 := by
    obtain ⟨C, hC, hc⟩ := hc
    exact w0.count_zero_of_no_solutions hf (ho 1) ⟨C, hC, hc 1⟩ (fun B hB rot k z hz hs =>
      h ⟨B, hB, rot, k, z, hz, hs⟩)
  exact hn (Continuation.count_equal ht w.regularBundle f hf ho (uniform_bound w.regularBundle hf h0 h1 hc) w0.sobolevEndpoint w1.sobolevEndpoint)

/-- A nonzero count rules out the standard smooth four-sphere. -/
public theorem not_diffeomorphicSphere (w : CountedEndpoint o P q n) (hn : n ≠ 0) :
    ¬ DiffeomorphicSphere X := by
  intro hs
  have ht : TopologicalSphere X := by
    obtain ⟨e, _⟩ := hs
    exact ⟨e⟩
  -- Use the pullback round metric.
  obtain ⟨r, _⟩ := hs.roundGeometry w.regularBundle w.solder
  have hg : r.g.SmoothMetric ⊤ := (Equation.good_ordinary r.smoothBundle r.smoothSolder).metric r.smoothBundle
  obtain ⟨θ, hθ, rfl, metric, B, hB, rfl, k, z, hz, hsol⟩ := w.exists_ordinary_solution ht hn hg
  have hz' : B.SmoothConfig 2 z := fun x => Bundle.SmoothConfigWithin.of_le (hz x) le_top
  have pos (x : X) : 0 ≤ θ.metric.scalar x := by rw [metric, r.scalar]; norm_num
  have hF := (Equation.vanish_of_scalar_nonneg hB (Equation.good_ordinary w.regularBundle hθ)
    rfl (fun _ => rfl) pos hz' hsol).2
  change θ.sd (B.adjointGaugeBundle.curvature z.A) = 0 at hF
  -- Vanishing of self-dual curvature contradicts the charge; just use
  -- the component at the first node of the triple.
  apply (negative_of_le_target k 0).not_ge
  refine charge_nonneg_of_Fplus_zero (B := B.adjointGaugeBundle)
    w.regularBundle hθ (hB.push SpinGaugeGroup.adj) hz'.A ?_
  rw [hF]
  intro x
  exact map_zero _

end Yamabe.RoundObstruction.CountedEndpoint

end OAI
