module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Surfaces
public import OAI.NumberTheory.Transcendence.Analytic.Manifold
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurveDisks

/-!
# Cusp plots

Bridge to OAI.NumberTheory.Transcendence.MixedTate.Elliptic's plots and q-chart result.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspPlotTheory

open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic

-- Tiny proof reused here (general library lemma), from local proof
-- in OAI.NumberTheory.Transcendence.PeriodRelations.IteratedIntegrals.Parshin.Zero, also used in CoverCosts.IvoryProof.
public lemma plane : Analytic.AtlasOK ℂ ℂ := by
  intro e he
  cases he
  exact ⟨fun _ _ => Analytic.regAt_id, fun _ _ => Analytic.regAt_id⟩

public lemma half : Analytic.AtlasOK ℂ ℍ := by
  intro e he
  have ec : ⇑e = ((↑) : ℍ → ℂ) := by cases he; rfl
  constructor
  · exact fun _ _ => ec.symm ▸ regAt_upper_coe
  · intro x hx
    apply regAt_upper_iff.mpr
    rw [← ec]
    exact Analytic.regAt_id.congr (Filter.EventuallyEq.symm (e.eventually_right_inverse hx))

public lemma q_iff {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    (n : ℕ) [NeZero n] (z : ℍ) {f : ℂ → S} :
    HolAt (f ∘ MCurve.q n) z ↔ HolAt f (MCurve.q n z) := by
  let := Analytic.Plots.ofManifold ℂ S
  have h := Analytic.Plots.atlasOK ℂ S
  exact (half.holAt_iff h).symm.trans
    ((MCurve.chart_q z).regAt_comp_iff.trans (plane.holAt_iff h))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspPlotTheory
