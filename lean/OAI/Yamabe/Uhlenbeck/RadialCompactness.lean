module
public import OAI.Yamabe.Uhlenbeck.RadialEstimatesDefs
public import OAI.Yamabe.Manifolds.FilterLimit.Space
import OAI.Yamabe.Uhlenbeck.RadialEstimates
import OAI.Yamabe.Manifolds.FilterLimit.Ascoli
import OAI.Yamabe.Manifolds.Bundle.RadialGauge

namespace OAI

/-! Compactness in radial gauge on bounded star domains,
from bounds on covariant jets of curvature and fields. -/

public section

set_option autoImplicit false
set_option maxSynthPendingDepth 8

namespace Yamabe.Uhlenbeck.RadialGauge

open Manifolds Set Filter Topology
open scoped ContDiff Yamabe.NormedInstances

variable
  {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {s : Set E4} {c : E4}

private theorem limits_of_uniform
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {I : Type} {u : Ultrafilter I} {f : I → E4 → V}
    (hs : IsOpen s) (hf : UniformDerivatives u f s) :
    ∃ w, ∀ x ∈ s, SmoothAt ⊤ (FilterLimit.extend₂ f w) ((.limitPoint : FilterLimit u), x) := by
  obtain ⟨C, hC⟩ := hf.bound 0
  let w (x : E4) := limUnder (u : Filter I) (fun i => f i x)
  have hlim (x) (hx : x ∈ s) : Tendsto (fun i => f i x) u (𝓝 (w x)) := by
    have hb : Metric.closedBall 0 C ∈ u.map (fun i => f i x) := hC.mono fun i hi => by
      change f i x ∈ Metric.closedBall 0 C
      simpa only [Metric.mem_closedBall, dist_zero_right, norm_iteratedFDeriv_zero] using hi x hx
    obtain ⟨b, _, hb⟩ := (isCompact_closedBall (0 : V) C).ultrafilter_le_nhds
      (u.map (fun i => f i x)) (le_principal_iff.mpr hb)
    change Tendsto (fun i => f i x) u (𝓝 b) at hb
    rwa [show w x = b from hb.limUnder_eq]
  refine ⟨w, fun _ hx =>
    FilterLimit.smoothAt_of_bounded (l := (u : Filter I)) (n := ⊤) (f := FilterLimit.extend₂ f w) hs ?_ ?_ ?_ hx⟩
  · simp only [top_add, FilterLimit.extend₂_at]
    exact hf.smooth
  · simp only [FilterLimit.extend₂_at, FilterLimit.extend₂_limitPoint]
    exact hlim
  · simp only [FilterLimit.extend₂_at]
    exact fun k _ => hf.bound k

private theorem radial_exists {P : Bundle E4 G} {A : Connection E4 G} (hn : RegularConnection P A s)
    (hs : StarConvex ℝ c s) :
    ∃ g, IsRadial P A c g s := by
  have hu : UniqueDiffOnLeaves s := uniqueDiffOnLeaves_selfModel.mpr hn.op.uniqueDiffOn
  have hP : P.RegularOn (⊤ + 1) s := hn.pb.of_le le_top
  refine ⟨P.radial A c, hn.conn.smoothFrameOn_radial hu hP hs, ?_⟩
  intro x hx
  rw [← Bundle.potentialWithin_of_mem_nhds (hn.op.mem_nhds hx)]
  exact hn.conn.potentialWithin_radial hu hP hs le_top hx

theorem exists_limits [CompactSpace G] [FiniteDimensional ℝ (Lie G)]
    {I : Type} (u : Ultrafilter I) {P : I → Bundle E4 G} {A : I → Connection E4 G}
    (hs : IsOpen s) (hb : Bornology.IsBounded s)
    (hc : c ∈ s) (hs' : StarConvex ℝ c s)
    (hn : ∀ᶠ i in (u : Filter I), RegularConnection (P i) (A i) s)
    (hF : CurvatureBounds u P A s) :
    ∃ g : I → E4 → G,
      (∀ᶠ i in (u : Filter I), (P i).SmoothFrameOn ⊤ (g i) s) ∧
      (∃ a, ∀ x ∈ s, SmoothAt ⊤ (FilterLimit.extend₂
        (fun i => (P i).potential (g i) (A i)) a) ((.limitPoint : FilterLimit u), x)) ∧
      (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        (ρ : G →G (V ≃L[ℝ] V)) (v : I → E4 → V),
        (∀ᶠ i in (u : Filter I), SmoothSection (P i) ρ (v i) s) →
        BoundedCovariantJets u P A ρ v s →
        ∃ w, ∀ x ∈ s, SmoothAt ⊤ (FilterLimit.extend₂
          (fun i y => ρ ((g i y)⁻¹) (v i y)) w) ((.limitPoint : FilterLimit u), x)) := by
  have hr : ∀ᶠ i in (u : Filter I), ∃ g, IsRadial (P i) (A i) c g s :=
    hn.mono fun _ hi => radial_exists hi hs'
  obtain ⟨g, hg⟩ := hr.choice
  refine ⟨g, hg.mono (fun _ hi => hi.frame),
    limits_of_uniform hs (uniform_pot hs hb hc hs' hn hF hg), ?_⟩
  intro V _ _ _ ρ v hv hJ
  exact limits_of_uniform hs (uniform_field hs hb hc hs' hn hF hg hv hJ)

end Yamabe.Uhlenbeck.RadialGauge

end
end OAI
