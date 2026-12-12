module

public import OAI.Yamabe.Manifolds.Riemannian.Christoffel
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.DifferentiateNormedSpaces
import OAI.Yamabe.Manifolds.Form.Linearity
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Lie.MatrixAdjoint
import OAI.Yamabe.Manifolds.Riemannian.TensorAlgebra
import OAI.Yamabe.Manifolds.Riemannian.LeviCivita
import OAI.Yamabe.Manifolds.BundleTangentRegularity

/-!
# Levi-Civita connection and curvature in linear coordinates

On a normed vector space the Koszul formula gives the Christoffel
coefficients. Their derivatives and commutators give the curvature.
-/

namespace OAI

public section

open Set
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds.Bundle.SmoothFiberMetricAt

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Riemannian E} {x : E}

/-- Metric coefficients are smooth. -/
theorem smoothAt_metric_normed {n : ℕ∞} (hg : g.SmoothMetricAt n x) : SmoothAt n g x := by
  have h := hg.smoothSectionWithin
  rw [tangentBundle_self, gram, hom_one_one, hom_one_one] at h
  exact h

variable [FiniteDimensional ℝ E]

/-- Connection coefficients are smooth, losing one derivative. -/
theorem smoothAt_leviCivita_normed (n : ℕ∞) (hg : g.SmoothMetricAt (n + 1) x) :
    SmoothAt n g.leviCivita x := by
  have h := hg.smoothConnectionAt_leviCivita n
  rw [tangentBundle_self, SmoothConnectionAt, smoothConnectionWithin_one_iff,
    tangentBundle_self, hom_one_one] at h
  exact h

/-- Coordinate Koszul formula. -/
theorem coordinate_koszul (hg : g.SmoothMetricAt 1 x) (u v w : E) :
    g x (g.leviCivita x u v) w = 2⁻¹ *
      (diff (fun z => g z v w) x u + diff (fun z => g z u w) x v -
       diff (fun z => g z u v) x w) := by
  have hd (a b c : E) : diff (fun z => g z b c) x a = diff g x a b c :=
    diffWithin_clm_apply (mem_univ _) uniqueDiffOnLeaves_univ hg.smoothAt_metric_normed
      (.comp (.apply ℝ ℝ c) (.apply ℝ _ b)) a
  rw [Riemannian.leviCivita_normed, Riemannian.apply_christoffel hg.isGram, hd, hd, hd]

/-- Coordinate curvature formula. -/
theorem curvature_normed (hg : g.SmoothMetricAt 2 x) (u v w : E) :
    g.curvature x u v w =
      diff (fun z => g.leviCivita z v w) x u - diff (fun z => g.leviCivita z u w) x v +
      (g.leviCivita x u (g.leviCivita x v w) - g.leviCivita x v (g.leviCivita x u w)) := by
  have hd (a b : E) : diff (fun z => g.leviCivita z b w) x a =
      diff (fun z => g.leviCivita z b) x a w :=
    diffWithin_clm_apply_const_apply (mem_univ _) uniqueDiffOnLeaves_univ
      ((hg.smoothAt_leviCivita_normed 1).clm_apply smoothAt_const) w a
  have h := hg.smoothConnectionAt_leviCivita 1
  rw [tangentBundle_self, SmoothConnectionAt, smoothConnectionWithin_one_iff] at h
  rw [hd, hd, Riemannian.curvature_apply, tangentBundle_self, curvature,
    one_curvatureWithin_apply, Lie.ad_gl,
      exteriorDerivativeWithin_of1_apply (mem_univ _) uniqueDiffOnLeaves_univ h, tangentBundle_self]
  rfl

end Yamabe.Manifolds.Bundle.SmoothFiberMetricAt

end

end OAI
