module

public import OAI.Yamabe.AntiSelfDual.Representations
public import OAI.Yamabe.Dirac.LowerOrderTerms
public import OAI.Yamabe.AntiSelfDual.CurvatureAlgebra
import OAI.Yamabe.Manifolds.SmoothGroupHom.RepresentationDerivative
import OAI.Yamabe.AntiSelfDual.Algebra

namespace OAI

set_option autoImplicit false
public section
namespace Yamabe.AntiSelfDual.Curvature
open Monopole Manifolds
open scoped Yamabe.NormedInstances RealInnerProductSpace
set_option maxSynthPendingDepth 8

variable {K : Type} [Group K] [TopologicalSpace K] [Space K] [LieGroup K]
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable (r : K →G SO4) (ρ : K →G (W ≃L[ℝ] W))

theorem plane (X : Lie K) (i j : Fin 4) (κ : ℝ)
    (hdiag : i = j → κ = 0)
    (hr : ∀ z, (SO4.gl.comp r).dLie X z =
      κ • (z j • E4.basis i - z i • E4.basis j)) :
    Plane i j κ (ρ.dLie X) ((sourceRepresentation r ρ).dLie X) ((targetRepresentation r ρ).dLie X) where
  diagonal := hdiag
  source a := by
    ext z
    rw [sourceRepresentation, SmoothGroupHom.dLie_arrowGL, hr, map_smul, map_sub, map_smul, map_smul]
    rw [add_apply, smul_apply, rot_apply, ContinuousLinearMap.comp_apply,
      add_comm, sub_eq_add_neg, ← smul_neg, neg_sub]
  target a := by
    refine (SmoothGroupHom.dLie_link₂ (SO4.gl.comp r) (sourceRepresentation r ρ) (targetRepresentation r ρ)
      symbol (OperatorIdentities.symbol_equiv r ρ) X (E4.basis i) a).trans ?_
    have hz : (SO4.gl.comp r).dLie X (E4.basis i) = -(κ • E4.basis j) := by
      rw [hr]
      obtain he | he := eq_or_ne i j
      · rw [hdiag he]; simp
      · simp [he.symm]
    rw [hz, map_neg, map_smul, neg_apply, smul_apply, add_comm, sub_eq_add_neg]

theorem plane_flat (X : Lie K) (i j : Fin 4) (κ : ℝ)
    (hdiag : i = j → κ = 0)
    (hr : ∀ z, (SO4.gl.comp r).dLie X z =
      κ • (z j • E4.basis i - z i • E4.basis j))
    (hρ : ρ.dLie X = 0) :
    Plane i j κ 0 ((sourceRepresentation r ρ).dLie X) ((targetRepresentation r ρ).dLie X) := by
  have h := plane r ρ X i j κ hdiag hr
  rw [hρ] at h
  exact h

end Yamabe.AntiSelfDual.Curvature

end

end OAI
