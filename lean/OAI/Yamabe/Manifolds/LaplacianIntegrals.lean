module

public import OAI.Yamabe.Manifolds.LaplacianDivergence
import OAI.Yamabe.Manifolds.LaplacianLinearity
import OAI.Yamabe.Manifolds.LaplacianMusical
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Bundle.Tensors

namespace OAI

/-!
# Vanishing integrals
-/

public section
noncomputable section
open MeasureTheory
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Unparameterized X] [RegularModel X ⊤] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SecondCountableTopology X]
  {g : Riemannian X}

theorem integral_covariantDivergence_eq_zero [LocallyCompactSpace X] (hg : g.SmoothMetric 1)
    {α : X → E →L[ℝ] ℝ} (hα : (tangentBundle X).dual.SmoothSection 1 α) (hc : HasCompactSupport α)
    (hzero : ∀ x, ¬ Inside x → α x = 0) :
    ∫ x, covariantDivergence g α x ∂g.volumeMeasure = 0 := by
  let Y := fun x => (g x).inverse (α x)
  have hy (x) (h : α x = 0) : Y x = 0 := by simp [Y, h]
  have hY : (tangentBundle X).SmoothSection 1 Y := fun x =>
    Bundle.SmoothSectionWithin.clm_apply (Bundle.SmoothFiberMetricWithin.sharp (hg x)) (hα x)
  have he : covariantDivergence g α = divergence g Y :=
    funext fun x => (divergence_sharp (hg x) (hα x)).symm
  rw [he]
  exact integral_divergence_eq_zero hg hY (hc.mono (fun x h hx => h (hy x hx)))
    (fun x hx => hy x (hzero x hx))

theorem integral_laplacian_eq_zero [CompactSpace X] [Boundaryless X]
    (hg : g.SmoothMetric 1) {f : X → ℝ} (hf : Smooth 2 f) :
    ∫ x, laplacian g f x ∂g.volumeMeasure = 0 := by
  rw [laplacian_eq_covariantDivergence]
  exact integral_covariantDivergence_eq_zero hg hf.smoothSection_dual_diff
    (.of_compactSpace _) (fun x hx => (hx (Boundaryless.inside x)).elim)

end Yamabe.Manifolds

end

end

end OAI
