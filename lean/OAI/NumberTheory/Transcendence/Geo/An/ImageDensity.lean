module

public import OAI.NumberTheory.Transcendence.Geo.An.Eval
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Polynomial.Basic
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart
public import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom

/-!
# Density in holomorphic images

The image of a connected complex manifold via a holomorphic map to
complex points of a scheme is Zariski irreducible; moreover preimage of
any Zariski open if nonempty is dense.
-/

public section

open OAI.NumberTheory.Transcendence.Analytic Filter Topology

namespace AlgebraicGeometry

variable {X : Scheme.{0}}

namespace Scheme.pt

variable {Y : Type*} [TopologicalSpace Y] [Plots Y] [CManifold Y]

/-- Preimage of Zariski open is dense if nonempty. -/
lemma dense_hol_preimage [PreconnectedSpace Y] {p : Y → X.pt ℂ}
    (hp : ∀ y, HolAt p y) {U : Set X} (hU : IsOpen U)
    (hne : {y | (p y).support ∈ U}.Nonempty) :
    Dense {y | (p y).support ∈ U} := by
  apply dense_iff_closure_eq.mpr
  apply IsClopen.eq_univ _ hne.closure
  refine ⟨isClosed_closure, isOpen_iff_mem_nhds.mpr fun y hy => ?_⟩
  obtain ⟨n,e,hey⟩ := CManifold.exists_dim y
  have hf : HolAt (p ∘ e.symm) (e y) :=
    (hp _).comp (e.symm.regAt (e.map_source hey))
  obtain ⟨R,_,g,q,hq,hq'⟩ := hf.plotAt
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp
    (((e.open_target.eventually_mem (e.map_source hey)).and hq).and hq'.eventually)
  let B := Metric.ball (e y) r
  have hd : ∀ᶠ z in 𝓝 y, e z ∈ B ∧ e.symm (e z) = z :=
    Eventually.and ((e.regAt hey).continuousAt (Metric.ball_mem_nhds _ hr)) (e.eventually_left_inv hey)
  obtain ⟨z,hz,hBz,heZ⟩ := ((mem_closure_iff_frequently.mp hy).and_eventually hd).exists
  have key (t : Cn n) (ht : t ∈ B) :
      (p (e.symm t)).support = g (q t).support :=
    congrArg support (hB ht).1.2
  have hu : g (q (e z)).support ∈ U := by rw [← key _ hBz, heZ]; exact hz
  obtain ⟨-,⟨s,rfl⟩,hs,hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show (q (e z)).support ∈ g ⁻¹' U from hu) (hU.preimage g.continuous)
  have ha : AnalyticOnNhd ℂ (fun t => (q t).toRingHom s) B :=
    fun _ ht => ((hB ht).2.apply s).analyticAt
  filter_upwards [hd] with w hw
  rw [mem_closure_iff_frequently, ← hw.2]
  intro h
  refine (Sp.complex_support_mem ..).mp hs
    (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball _ _).isPreconnected hw.1 ?_ hBz)
  filter_upwards [(e.symm.regAt (hB hw.1).1.1).continuousAt.tendsto.eventually h,
    Metric.isOpen_ball.mem_nhds hw.1] with t ht htB
  by_contra hne'
  apply ht
  show (p (e.symm t)).support ∈ U
  rw [key _ htB]
  exact hsub ((Sp.complex_support_mem ..).mpr hne')

lemma isIrreducible_hol_range [ConnectedSpace Y] {p : Y → X.pt ℂ}
    (hp : ∀ y, HolAt p y) : IsIrreducible (Set.range (support ∘ p)) := by
  refine ⟨Set.range_nonempty _, ?_⟩
  rintro U V hU hV ⟨-,⟨y,rfl⟩,hy⟩ ⟨-,⟨z,rfl⟩,hz⟩
  have hc : Continuous (support ∘ p) :=
    continuous_support.comp (continuous_iff_continuousAt.mpr fun y => (hp y).continuousAt)
  obtain ⟨w,hw,hw'⟩ := dense_iff_inter_open.mp
    (dense_hol_preimage hp hV ⟨z,hz⟩) _ (hU.preimage hc) ⟨y,hy⟩
  exact ⟨_,⟨w,rfl⟩,hw,hw'⟩

end Scheme.pt

namespace SFT

variable {k : Type} [Field k] (S : SchFT k) (c : (Sp k).pt ℂ)
  [CManifold (S.pt c)]

lemma dense_hol_preimage [PreconnectedSpace (S.pt c)]
    {U : Set S.X} (hU : IsOpen U) (hne : U.Nonempty) :
    Dense {p : S.pt c | p.val.support ∈ U} :=
  Scheme.pt.dense_hol_preimage (fun _ => regAt_subtype_val) hU
    (S.π.exists_geom_of_locallyClosed c hne hU.isLocallyClosed)

lemma irreducibleSpace_of_complex [ConnectedSpace (S.pt c)] : IrreducibleSpace S.X := by
  rw [irreducibleSpace_def]
  change IsIrreducible (Set.univ : Set S.X)
  rw [← (S.denseRange_geom c).closure_range]
  exact (Scheme.pt.isIrreducible_hol_range (Y := S.pt c) (p := Subtype.val) (fun _ => regAt_subtype_val)).closure

end SFT

end AlgebraicGeometry
