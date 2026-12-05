module

public import OAI.Yamabe.RoundSphere.RoundGeometry
public import OAI.Yamabe.Manifolds.Solder.FrameConnection
import OAI.Yamabe.RoundSphere.ChartOrientation
import OAI.Yamabe.Fredholm.LinearSign
import OAI.Yamabe.Manifolds.Solder.Curvature
import OAI.Yamabe.Manifolds.Riemannian.LeviCivita
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Riemannian.TensorAlgebra
import OAI.Yamabe.Manifolds.Bundle.Curvature
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Lie.MatrixAdjoint
import OAI.Yamabe.Manifolds.Form.Linearity
import OAI.Yamabe.Manifolds.BundleTangentFrame
import OAI.Yamabe.Monopole.SpinFull
import Mathlib.Tactic.Module

namespace OAI

/-!
# round sphere curvature

First some preliminary Christoffel symbol identities particular to
stereographic coordinates, and compatibility of the Manifolds curvature tensor
definition at the level of coordinate spaces with the direct formula (via
derivatives of Christoffel symbols). Hence the stereographic-coordinate
metric has sectional curvature 1. By naturality, so does any metric from a
sphere package on X. Finally read off the associated solder Levi Civita
curvature form and take the scalar trace.
-/

noncomputable section

/-! Christoffel formula in stereographic coordinates. -/

namespace Yamabe.RoundSphere.Christoffel

open scoped Yamabe.NormedInstances RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Christoffel symbols divided by ρ. -/
def T : E →L[ℝ] E →L[ℝ] E →L[ℝ] E :=
  let p : E →L[ℝ] E →L[ℝ] E →L[ℝ] E := InnerProductSpace.rankOne ℝ
  p - p.flip -
    (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] E)).flip
      (ContinuousLinearMap.id ℝ E) ∘L innerSL ℝ

theorem T_apply (x u v : E) :
    T x u v = ⟪u, v⟫ • x - ⟪x, v⟫ • u - ⟪x, u⟫ • v := rfl

def gamma (x : E) : E →L[ℝ] E →L[ℝ] E := conformalFactor x • T x

theorem gamma_apply (x u v : E) :
    gamma x u v = conformalFactor x • T x u v := rfl

theorem eq_gamma (x : E) (A : E →L[ℝ] E →L[ℝ] E)
    (symm : ∀ u v, A u v = A v u)
    (metric : ∀ u v w,
      -2 * conformalFactor x ^ 3 * ⟪x, u⟫ * ⟪v, w⟫ =
        conformalFactor x ^ 2 * ⟪A u v, w⟫ + conformalFactor x ^ 2 * ⟪v, A u w⟫) :
    A = gamma x := by
  ext u v
  apply ext_inner_right ℝ
  intro w
  have h₁ := metric u v w
  have h₂ := metric v w u
  have h₃ := metric w u v
  rw [symm v u] at h₂
  rw [symm w u, symm w v] at h₃
  apply mul_left_cancel₀ (pow_ne_zero 2 (conformalFactor_pos x).ne')
  rw [gamma_apply, T_apply]
  simp only [real_inner_smul_left, inner_sub_left]
  simp only [real_inner_comm] at h₁ h₂ h₃ ⊢
  linear_combination (h₃ - h₁ - h₂) / 2

theorem d_gamma (x u v w : E) :
    fderiv ℝ gamma x u v w =
      conformalFactor x • T u v w + (-(conformalFactor x) ^ 2 * ⟪x, u⟫) • T x v w := by
  unfold gamma
  rw [((conformalFactor_hasFDerivAt x).fun_smul T.hasFDerivAt).fderiv]
  rfl

theorem curvature (x u v w : E) :
    fderiv ℝ gamma x u v w - fderiv ℝ gamma x v u w +
      (gamma x u (gamma x v w) - gamma x v (gamma x u w)) =
    (conformalFactor x ^ 2 * ⟪v, w⟫) • u - (conformalFactor x ^ 2 * ⟪u, w⟫) • v := by
  simp only [d_gamma, gamma_apply, T_apply, inner_sub_right, real_inner_smul_right]
  rw [real_inner_self_eq_norm_sq]
  simp only [real_inner_comm]
  match_scalars <;> unfold conformalFactor <;> field_simp <;> ring

end Yamabe.RoundSphere.Christoffel

/-! Curvature formula in a vector space. -/

namespace Yamabe.RoundSphere.ConformalGeometry

open Manifolds
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Set E} {x : E}

theorem drW_normed_of1 {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : E → E →L[ℝ] V) (hs : UniqueDiffWithinAt ℝ s x) (u v : E) :
    exteriorDerivativeWithin (fun y => Alternating.of1 (A y)) s x ![u, v] =
      fderivWithin ℝ A s x u v - fderivWithin ℝ A s x v u := by
  change exteriorDerivativeWithin (Alternating.equiv1 ∘ A) _ _ _ = _
  rw [exteriorDerivativeWithin_normed, extDerivWithin,
    ContinuousAlternatingMap.alternatizeUncurryFin_apply, Alternating.equiv1.comp_fderivWithin hs,
    Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, sub_eq_add_neg]
  rfl

theorem curvatureW_normed [FiniteDimensional ℝ E] (g : Riemannian E)
    (hs : UniqueDiffWithinAt ℝ s x) (u v w : E) :
    let A := g.leviCivitaWithin s
    g.curvatureWithin s x u v w =
      fderivWithin ℝ A s x u v w - fderivWithin ℝ A s x v u w +
      (A x u (A x v w) - A x v (A x u w)) := by
  dsimp only
  rw [Riemannian.curvatureWithin_apply, tangentBundle_self, Bundle.one_curvatureWithin_apply, drW_normed_of1 _ hs, Lie.ad_gl]
  rfl

end Yamabe.RoundSphere.ConformalGeometry

/-! round sphere curvature via stereographic coordinates. -/

namespace Yamabe.RoundSphere.ConformalGeometry

open Manifolds Monopole
open scoped Yamabe.NormedInstances RealInnerProductSpace
set_option maxSynthPendingDepth 8

section StereoMetric

def gₛ : Riemannian E4 := fun x => conformalFactor x ^ 2 • Gram.std E4

theorem gₛ_apply (x u v : E4) : gₛ x u v = conformalFactor x ^ 2 * ⟪u, v⟫ := rfl

theorem diff_gₛ (x u v w : E4) :
    diff gₛ x u v w = -2 * conformalFactor x ^ 3 * ⟪x, u⟫ * ⟪v, w⟫ := by
  rw [diff_selfModel]
  unfold gₛ
  rw [(((conformalFactor_hasFDerivAt x).pow 2).smul_const (Gram.std E4)).fderiv]
  change ((_ : ℝ) * (-(conformalFactor x)^2 * ⟪x, u⟫)) * ⟪v, w⟫ = _
  ring

theorem lc_gₛ (hg : gₛ.SmoothMetric 1) : gₛ.leviCivita = Christoffel.gamma := by
  funext x
  apply Christoffel.eq_gamma _ _ ((hg x).leviCivita_symm)
  intro u v w
  rw [← diff_gₛ, (hg x).diff_metric, gₛ_apply, gₛ_apply]

theorem curvature_gₛ (hg : gₛ.SmoothMetric 1) (x u v w : E4) :
    gₛ.curvature x u v w = gₛ x v w • u - gₛ x u w • v := by
  rw [Riemannian.curvature, curvatureW_normed _ uniqueDiffWithinAt_univ]
  rw [fderivWithin_univ, show gₛ.leviCivitaWithin Set.univ = _ from lc_gₛ hg,
    Christoffel.curvature, gₛ_apply, gₛ_apply]

end StereoMetric

variable {X : Type} [TopologicalSpace X] [Space X] [Model X E4] [RegularModel X ⊤]
  {P : Bundle X SO4} (r : RoundGeometry P)

theorem localCurv (p : StereographicCharts X)
    (h : ∀ x : E4, ∃ a : SO4, ∀ v, r.solderForm (p.f x) (diff p.f x v) = conformalFactor x • SO4.val a v)
    (x : X) (hx : x ∈ p.region) (u v w : E4) :
    r.g.curvature x u v w = r.g x v w • u - r.g x u w • v := by
  have hi (y : E4) : (diff p.f y).IsInvertible :=
    (r.pos_of_conformal p.f h y (Set.mem_univ y)).isInvertible
  have hg : r.g.SmoothMetric ⊤ := r.smoothSolder.metric
  have he : r.g.pull p.f = gₛ := by
    funext y
    ext a b
    change ⟪r.solderForm (p.f y) (diff p.f y a), r.solderForm (p.f y) (diff p.f y b)⟫ = _
    obtain ⟨R, hR⟩ := h y
    rw [hR, hR, real_inner_smul_left, real_inner_smul_right,
      (SO4.val R).inner_map_map, gₛ_apply, pow_two, mul_assoc]
  have hs : gₛ.SmoothMetric 1 := by
    rw [← he]
    intro y
    exact Bundle.SmoothFiberMetricAt.pullRiem ((hg _).of_le le_top) ((p.smooth y).of_le le_top) (hi y).injective
  rw [← p.range] at hx
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨u, rfl⟩ := (hi y).surjective u
  obtain ⟨v, rfl⟩ := (hi y).surjective v
  obtain ⟨w, rfl⟩ := (hi y).surjective w
  rw [← Riemannian.curvature_pull ((p.smooth y).of_le le_top) (hi y) ((hg _).of_le le_top),
    he, curvature_gₛ hs, map_sub, map_smul, map_smul, ← he]
  rfl

public theorem curvature (x : X) (u v w : E4) :
    r.g.curvature x u v w = r.g x v w • u - r.g x u w • v := by
  rcases r.cover x with h|h
  · exact localCurv r r.positiveChart (fun y => ⟨_, r.conformal_pos y⟩) x h u v w
  · exact localCurv r r.negativeChart (fun y => ⟨_, r.conformal_neg y⟩) x h u v w

public theorem curv_lc (x : X) (u v a : E4) :
    OrthogonalAction.actionDerivative SO4 E4 (P.curvature (r.solderForm.leviCivita P) x ![u, v]) a =
      ⟪r.solderForm x v, a⟫ • r.solderForm x u - ⟪r.solderForm x u, a⟫ • r.solderForm x v := by
  have h : P.SmoothSolderAt 2 r.solderForm x := (r.smoothSolder x).of_le le_top
  obtain ⟨w, rfl⟩ := h.isInvertible.surjective a
  rw [h.curvature_leviCivita SO4.full ((r.smoothBundle x).of_le le_top)]
  change r.solderForm x (r.g.curvature x u v w) = _
  rw [curvature, map_sub, map_smul, map_smul]
  rfl

public theorem scalar (x : X) : r.g.scalar x = 12 := by
  have h : P.SmoothSolderAt 2 r.solderForm x := (r.smoothSolder x).of_le le_top
  let e := E4.basis
  refine (h.scalar SO4.full ((r.smoothBundle x).of_le le_top) e).trans ?_
  calc
    _ = ∑ i : Fin 4, ∑ j : Fin 4, ((1:ℝ) - if i = j then 1 else 0) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [curv_lc, h.iso.self_apply_inverse, h.iso.self_apply_inverse, Gram.std_apply,
        inner_sub_left, real_inner_smul_left, real_inner_smul_left]
      simp [orthonormal_iff_ite.mp e.orthonormal, eq_comm]
    _ = 12 := by norm_num [Finset.sum_sub_distrib]

end Yamabe.RoundSphere.ConformalGeometry

end
end OAI

namespace OAI

public section

namespace Yamabe.RoundSphere.RoundGeometry

open Manifolds Monopole
open scoped Yamabe.NormedInstances RealInnerProductSpace

variable {X : Type} [TopologicalSpace X] [Space X] [Model X E4] [RegularModel X ⊤]
  {P : Bundle X SO4} (r : RoundGeometry P)

theorem curvature (x : X) (u v w : E4) :
    r.g.curvature x u v w = r.g x v w • u - r.g x u w • v :=
  ConformalGeometry.curvature r x u v w

theorem scalar (x : X) : r.g.scalar x = 12 :=
  ConformalGeometry.scalar r x

theorem curv_lc (x : X) (u v a : E4) :
    OrthogonalAction.actionDerivative SO4 E4 (P.curvature (r.solderForm.leviCivita P) x ![u, v]) a =
      ⟪r.solderForm x v, a⟫ • r.solderForm x u - ⟪r.solderForm x u, a⟫ • r.solderForm x v :=
  ConformalGeometry.curv_lc r x u v a

end Yamabe.RoundSphere.RoundGeometry

end

end OAI
