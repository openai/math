module

public import OAI.Yamabe.Manifolds.Tube.CollarOrientation
public import OAI.Yamabe.Manifolds.Orientation.TopForms
public import OAI.Yamabe.Manifolds.Tube.Gluing
public import OAI.Yamabe.Manifolds.Tube.Covers
public import OAI.Yamabe.Manifolds.MeasuredManifold
import OAI.Yamabe.Manifolds.Stokes.Localization

namespace OAI

public section

set_option maxSynthPendingDepth 8

open Set Filter Topology
open scoped Yamabe.NormedInstances

namespace Yamabe.Manifolds

universe u v a b c d

venues.{u, v} X E
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {n : ℕ} {o : Orientation X} {s : Set X} {ω : Form X V n}

namespace Orientation

/-- Stokes' theorem on a boundaryless manifold. -/
theorem stokes_zero [Boundaryless X] (hx : Module.finrank ℝ E = n + 1) (ho : o.Regular)
    (hω : ((1 : VectorBundle X V).forms n).SmoothSection 1 ω) (hc : HasCompactSupport ω) :
    o.integralForm univ (exteriorDerivative ω) = 0 :=
  (Stokes.CompactForm.of_support hω hc).stokes_zero hx ho uniqueDiffOnLeaves_univ MeasurableSet.univ
    (fun x _ => ⟨Boundaryless.inside x, univ_mem⟩)

/-- If the support lies in the interior. -/
theorem stokes_zero_inside (hx : Module.finrank ℝ E = n + 1) (ho : o.Regular)
    (hω : ((1 : VectorBundle X V).forms n).SmoothSection 1 ω) (hc : HasCompactSupport ω)
    (hi : ∀ x ∈ tsupport ω, Inside x) :
    o.integralForm univ (exteriorDerivative ω) = 0 :=
  (Stokes.CompactForm.of_support hω hc).stokes_zero hx ho uniqueDiffOnLeaves_univ MeasurableSet.univ
    (fun x hk => ⟨hi x hk, univ_mem⟩)

/-- Compact support in the interior of a domain. -/
theorem stokes_zero_on (hx : Module.finrank ℝ E = n + 1) (ho : o.RegularOn s)
    (hs : UniqueDiffOnLeaves s) (hm : MeasurableSet s) (hω : ((1 : VectorBundle X V).forms n).SmoothSectionOn 1 ω s)
    {K : Set X} (hK : IsCompact K) (hsub : K ⊆ s) (hsupp : ∀ x ∈ s, x ∉ K → ω x = 0)
    (hi : ∀ x ∈ K, Inside x ∧ s ∈ 𝓝 x) :
    o.integralForm s (exteriorDerivativeWithin ω s) = 0 :=
  Stokes.CompactForm.stokes_zero ⟨hω, hK, hsub, hsupp⟩ hx ho hs hm hi

end Orientation

namespace Tube

venues.{a, b} Y F

variable [CompactSpace Y] [Boundaryless Y] (t : Tube X Y) {p : Orientation Y}

/-- Stokes' theorem on a manifold with compact collared boundary. -/
theorem stokes (hx : Module.finrank ℝ E = n + 1) (hy : Module.finrank ℝ F = n) (ho : o.Regular)
    (ht : t.Regular) (hcov : t.Covers) (hp : t.Oriented o p)
    (hω : ((1 : VectorBundle X V).forms n).SmoothSection 1 ω) (hc : HasCompactSupport ω) :
    o.integralForm univ (exteriorDerivative ω) =
      t.side.boundarySign • p.integralForm univ (pullForm t.centralSlice ω) :=
  (Stokes.CompactForm.of_support hω hc).stokes hx hy ho uniqueDiffOnLeaves_univ MeasurableSet.univ ht hp
    (fun x _ => (hcov x).imp_left fun h => ⟨h, univ_mem⟩)

theorem stokes_on (hx : Module.finrank ℝ E = n + 1) (hy : Module.finrank ℝ F = n)
    (ho : o.RegularOn s) (hs : UniqueDiffOnLeaves s) (hm : MeasurableSet s)
    (ht : t.RegularOn s) (hp : t.Oriented o p)
    (hω : ((1 : VectorBundle X V).forms n).SmoothSectionOn 1 ω s)
    {K : Set X} (hK : IsCompact K) (hsub : K ⊆ s) (hsupp : ∀ x ∈ s, x ∉ K → ω x = 0)
    (hcov : ∀ x ∈ K, (Inside x ∧ s ∈ 𝓝 x) ∨ x ∈ t.seam) :
    o.integralForm s (exteriorDerivativeWithin ω s) =
      t.side.boundarySign • p.integralForm univ (pullForm t.centralSlice ω) :=
  Stokes.CompactForm.stokes ⟨hω, hK, hsub, hsupp⟩ hx hy ho hs hm ht hp hcov

venues.{c, d} Z G

variable [CompactSpace Z] [Boundaryless Z] (t' : Tube X Z) {q : Orientation Z}

theorem stokes_two (hx : Module.finrank ℝ E = n + 1)
    (hy : Module.finrank ℝ F = n) (hz : Module.finrank ℝ G = n)
    (ho : o.Regular) (ht : t.Regular) (ht' : t'.Regular) (hp : t.Oriented o p) (hq : t'.Oriented o q)
    (hdis : Disjoint t.seam t'.seam) (hcov : ∀ x, Inside x ∨ x ∈ t.seam ∨ x ∈ t'.seam)
    (hω : ((1 : VectorBundle X V).forms n).SmoothSection 1 ω) (hc : HasCompactSupport ω) :
    o.integralForm univ (exteriorDerivative ω) =
      t.side.boundarySign • p.integralForm univ (pullForm t.centralSlice ω) +
      t'.side.boundarySign • q.integralForm univ (pullForm t'.centralSlice ω) :=
  (Stokes.CompactForm.of_support hω hc).stokes_two hx hy hz ho uniqueDiffOnLeaves_univ MeasurableSet.univ
    ht ht' hp hq hdis (fun x _ => (hcov x).imp_left fun h => ⟨h, univ_mem⟩)

theorem stokes_two_on (hx : Module.finrank ℝ E = n + 1)
    (hy : Module.finrank ℝ F = n) (hz : Module.finrank ℝ G = n)
    (ho : o.RegularOn s) (hs : UniqueDiffOnLeaves s) (hm : MeasurableSet s)
    (ht : t.RegularOn s) (ht' : t'.RegularOn s) (hp : t.Oriented o p) (hq : t'.Oriented o q)
    (hdis : Disjoint t.seam t'.seam)
    (hω : ((1 : VectorBundle X V).forms n).SmoothSectionOn 1 ω s)
    {K : Set X} (hK : IsCompact K) (hsub : K ⊆ s) (hsupp : ∀ x ∈ s, x ∉ K → ω x = 0)
    (hcov : ∀ x ∈ K, (Inside x ∧ s ∈ 𝓝 x) ∨ x ∈ t.seam ∨ x ∈ t'.seam) :
    o.integralForm s (exteriorDerivativeWithin ω s) =
      t.side.boundarySign • p.integralForm univ (pullForm t.centralSlice ω) +
      t'.side.boundarySign • q.integralForm univ (pullForm t'.centralSlice ω) :=
  Stokes.CompactForm.stokes_two ⟨hω, hK, hsub, hsupp⟩ hx hy hz ho hs hm ht ht' hp hq hdis hcov

end Tube

end Yamabe.Manifolds

end
end OAI
