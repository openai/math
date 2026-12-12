module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CutoffTransfer

/-!
# Metric domination on a compactified intermediate cover

*Arithmetic estimates* L7766–69.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open SurfaceEnergy
open scoped UpperHalfPlane

universe u

class MetricDominationLaws : Prop where
  foreshore
      {S U : Type}
      [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {q : ℍ → S} {g : ConformalMetric S}
      (hq : Fleet .hyp q) (hg : Fits .hyp q g)
      {p : U → S} (r : Roof p) :
    (∃ (a : ℍ → r.T) (h : ConformalMetric r.T),
      Fleet .hyp a ∧ Fits .hyp a h ∧ h.Pull g r.b ∧
      ∀ k : ConformalMetric r.cap.X, ∃ C : ℝ, 0 < C ∧
        ∀ x y, k.d (r.cap.ι x) (r.cap.ι y) ≤ C * h.d x y) ∧
    ∀ {X : Type u} [MetricSpace X] (F : r.cap.X → X), Lip F →
      ∃ K, ∀ x, g.BondDomination p (F ∘ r.cap.ι ∘ r.q) x K

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
