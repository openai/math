module
public import OAI.Yamabe.TorusCap.TangentialTrace.Components
public import OAI.Yamabe.TorusCap.FourierGradient
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import OAI.Yamabe.TorusCap.SpectralDecomposition

namespace OAI

/-!
# Boundary spectral projections

Composition, reference dependence and energy identities for spectral projections.
-/

namespace Yamabe.TorusCap
public noncomputable section

open Yamabe Monopole Manifolds
open scoped RealInnerProductSpace

open scoped Topology ContDiff

namespace TangentialTrace

/-! ### Composition -/

@[simp]
lemma projection_projection (t : TorusAngles) (s r : SpectralComponent) (u : TangentialTrace) :
    projection t s (projection t r u) = if s = r then projection t s u else 0 :=
  (SpectralAnalysis.proj_proj t s r u)

lemma projection_split (t : TorusAngles) (u : TangentialTrace) :
    projection t .positive u + projection t .negative u + projection t .longitudinal u + projection t .low u = u :=
  (SpectralAnalysis.proj_split t u)

lemma inner_projection (t : TorusAngles) (s : SpectralComponent) (u v : TangentialTrace) :
    ⟪projection t s u, v⟫ = ⟪u, projection t s v⟫ :=
  (SpectralAnalysis.inner_proj t s u v)

lemma l2inner_projection (t : TorusAngles) (s : SpectralComponent) (u v : TangentialTrace) :
    (∫ y, ⟪projection t s u y, v y⟫) = ∫ y, ⟪u y, projection t s v y⟫ :=
  (SpectralAnalysis.l2inner_proj t s u v)

lemma norm_projection_le (t : TorusAngles) (s : SpectralComponent) : ‖projection t s‖ ≤ 1 :=
  (SpectralAnalysis.norm_proj_le t s)

/-! ### Characterizations -/

lemma projection_lowMode_eq_self_iff (t : TorusAngles) (u : TangentialTrace) :
    projection t .low u = u ↔ Parallel t u :=
  (SpectralAnalysis.proj_lowMode_eq_self_iff t u)

lemma parallel_projection_lowMode (t : TorusAngles) (u : TangentialTrace) : Parallel t
    (projection t .low u) :=
  (projection_lowMode_eq_self_iff ..).mp (by simp)

lemma projection_longitudinal_eq_zero_iff (t : TorusAngles) (u : TangentialTrace) :
    projection t .longitudinal u = 0 ↔ Coulomb t u :=
  (SpectralAnalysis.proj_longitudinal_eq_zero_iff t u)

lemma projection_longitudinal_eq_self_iff (t : TorusAngles) (u : TangentialTrace) :
    projection t .longitudinal u = u ↔ ∃ ξ, grad t ξ = u :=
  (SpectralAnalysis.proj_longitudinal_eq_self_iff t u)

lemma boundaryHessian_projection_longitudinal (t : TorusAngles) (u : TangentialTrace) (y : Tor3) :
    boundaryHessian t (projection t .longitudinal u) y = 0 :=
  (SpectralAnalysis.boundaryHessian_proj_longitudinal t u y)

lemma boundaryHessian_projection_lowMode (t : TorusAngles) (u : TangentialTrace) (y : Tor3) :
    boundaryHessian t (projection t .low u) y = 0 :=
  (SpectralAnalysis.boundaryHessian_proj_lowMode t u y)

lemma projection_pos_eigen {t : TorusAngles} {u : TangentialTrace} {μ : ℝ}
    (hu : ∀ y, boundaryHessian t u y = μ • u y) :
    projection t .positive u = if 0 < μ then u else 0 :=
  (SpectralAnalysis.proj_pos_eigen hu)

lemma projection_neg_eigen {t : TorusAngles} {u : TangentialTrace} {μ : ℝ}
    (hu : ∀ y, boundaryHessian t u y = μ • u y) :
    projection t .negative u = if μ < 0 then u else 0 :=
  (SpectralAnalysis.proj_neg_eigen hu)

lemma projection_intertwine {t₁ t₂ : TorusAngles} (A : TangentialTrace →L[ℝ] TangentialTrace)
    (hB : ∀ (u : TangentialTrace) (μ : ℝ), (∀ y, boundaryHessian t₁ u y = μ • u y) →
      ∀ y, boundaryHessian t₂ (A u) y = μ • A u y)
    (hP : ∀ u : TangentialTrace, Parallel t₁ u → Parallel t₂ (A u))
    (hG : ∀ ξ, ∃ η, A (grad t₁ ξ) = grad t₂ η)
    (s : SpectralComponent) (u : TangentialTrace) :
    projection t₂ s (A u) = A (projection t₁ s u) :=
  (SpectralAnalysis.proj_intertwine A hB hP hG s u)

/-! ### Center motion -/

lemma projection_comm_lowMode (t : TorusAngles) (s : SpectralComponent) (r : TorusAngles)
    (u : TangentialTrace) :
    projection t s (projection r .low u) = projection r .low (projection t s u) :=
  (SpectralAnalysis.proj_comm_lowMode t s r u)

lemma analyticAt_projection (r : TorusAngles) (s : SpectralComponent) :
    AnalyticAt ℝ (fun t => projection t s ∘L (1 - projection r .low)) r :=
  (SpectralAnalysis.analyticAt_proj r s)

lemma contDiffAt_projection (r : TorusAngles) (s : SpectralComponent) :
    ContDiffAt ℝ ∞ (fun t => projection t s ∘L (1 - projection r .low)) r :=
  (analyticAt_projection r s).contDiffAt

lemma eventually_projection_lowMode (r : TorusAngles) :
    ∀ᶠ t in 𝓝 r, ∀ u, projection t .low (projection r .low u) = projection t .low u :=
  (SpectralAnalysis.eventually_proj_lowMode r)

lemma isCompact_projection_sub (t : TorusAngles) (s : SpectralComponent) (r : TorusAngles) :
    IsCompactOperator (projection t s - projection r s : TangentialTrace →L[ℝ] TangentialTrace) :=
  (SpectralAnalysis.isCompact_proj_sub t s r)

/-! ### L² energies -/

lemma energyB_projection (t : TorusAngles) (s : SpectralComponent) (u v : TangentialTrace) :
    energyB t (projection t s u) v = energyB t u (projection t s v) :=
  (SpectralAnalysis.energyB_proj t s u v)

lemma energyB_projection_lowMode (t r : TorusAngles) (u v : TangentialTrace) :
    energyB t (projection r .low u) v = energyB t u (projection r .low v) :=
  (SpectralAnalysis.energyB_proj_lowMode t r u v)

lemma energyB_pos_gap (r : TorusAngles) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝 r,
      ∀ u : TangentialTrace, projection t .positive u = u → projection r .low u = 0 →
        c * (∫ y, ‖u y‖ ^ 2) ≤ energyB t u u :=
  (SpectralAnalysis.energyB_pos_gap r)

lemma energyB_neg_gap (r : TorusAngles) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝 r,
      ∀ u : TangentialTrace, projection t .negative u = u → projection r .low u = 0 →
        c * (∫ y, ‖u y‖ ^ 2) ≤ -energyB t u u :=
  (SpectralAnalysis.energyB_neg_gap r)

lemma energyB_pos_nonneg (t : TorusAngles) (u : TangentialTrace) :
    0 ≤ energyB t (projection t .positive u) (projection t .positive u) :=
  (SpectralAnalysis.energyB_pos_nonneg t u)

end TangentialTrace

namespace FullTrace

lemma plus_minus_lowMode (t : TorusAngles) (u : FullTrace) : plus t u + minus t u + lowMode t u = u :=
  (SpectralAnalysis.plus_minus_lowMode t u)

lemma inner_plus (t : TorusAngles) (u v : FullTrace) :
    ⟪plus t u, v⟫ = ⟪u, plus t v⟫ :=
  (SpectralAnalysis.inner_plus t u v)

lemma l2inner_plus (t : TorusAngles) (u v : FullTrace) :
    (∫ y, ⟪(plus t u).eval y, v.eval y⟫) = ∫ y, ⟪u.eval y, (plus t v).eval y⟫ :=
  (SpectralAnalysis.l2inner_plus t u v)

@[simp]
lemma plus_plus (t : TorusAngles) (u : FullTrace) : plus t (plus t u) = plus t u :=
  (SpectralAnalysis.plus_plus t u)

@[simp]
lemma plus_minus (t : TorusAngles) (u : FullTrace) : plus t (minus t u) = 0 :=
  (SpectralAnalysis.plus_minus t u)

@[simp]
lemma plus_lowMode (t : TorusAngles) (u : FullTrace) : plus t (lowMode t u) = 0 :=
  (SpectralAnalysis.plus_lowMode t u)

lemma inner_minus (t : TorusAngles) (u v : FullTrace) :
    ⟪minus t u, v⟫ = ⟪u, minus t v⟫ :=
  (SpectralAnalysis.inner_minus t u v)

lemma l2inner_minus (t : TorusAngles) (u v : FullTrace) :
    (∫ y, ⟪(minus t u).eval y, v.eval y⟫) = ∫ y, ⟪u.eval y, (minus t v).eval y⟫ :=
  (SpectralAnalysis.l2inner_minus t u v)

@[simp]
lemma minus_plus (t : TorusAngles) (u : FullTrace) : minus t (plus t u) = 0 :=
  (SpectralAnalysis.minus_plus t u)

@[simp]
lemma minus_minus (t : TorusAngles) (u : FullTrace) : minus t (minus t u) = minus t u :=
  (SpectralAnalysis.minus_minus t u)

@[simp]
lemma minus_lowMode (t : TorusAngles) (u : FullTrace) : minus t (lowMode t u) = 0 :=
  (SpectralAnalysis.minus_lowMode t u)

lemma inner_lowMode (t : TorusAngles) (u v : FullTrace) :
    ⟪lowMode t u, v⟫ = ⟪u, lowMode t v⟫ :=
  (SpectralAnalysis.inner_lowMode t u v)

lemma l2inner_lowMode (t : TorusAngles) (u v : FullTrace) :
    (∫ y, ⟪(lowMode t u).eval y, v.eval y⟫) = ∫ y, ⟪u.eval y, (lowMode t v).eval y⟫ :=
  (SpectralAnalysis.l2inner_lowMode t u v)

@[simp]
lemma lowMode_plus (t : TorusAngles) (u : FullTrace) : lowMode t (plus t u) = 0 :=
  (SpectralAnalysis.lowMode_plus t u)

@[simp]
lemma lowMode_minus (t : TorusAngles) (u : FullTrace) : lowMode t (minus t u) = 0 :=
  (SpectralAnalysis.lowMode_minus t u)

@[simp]
lemma lowMode_lowMode (t : TorusAngles) (u : FullTrace) : lowMode t (lowMode t u) = lowMode t u :=
  (SpectralAnalysis.lowMode_lowMode t u)

lemma finite_lowMode (t : TorusAngles) : FiniteDimensional ℝ (lowMode t).range :=
  (SpectralAnalysis.finite_lowMode t)

lemma lowMode_eq_self_iff (t : TorusAngles) (u : FullTrace) :
    lowMode t u = u ↔ ∀ y, BoundaryFiber.boundaryHessian t u.eval y = 0 :=
  (SpectralAnalysis.lowMode_eq_self_iff t u)

lemma tan_lowMode (t : TorusAngles) (u : FullTrace) :
    tan (lowMode t u) = TangentialTrace.projection t .low (tan u) :=
  (SpectralAnalysis.tan_lowMode t u)

lemma lowMode_ofTan (t : TorusAngles) (u : TangentialTrace) :
    lowMode t (ofTan u) = ofTan (TangentialTrace.projection t .low u) :=
  (SpectralAnalysis.lowMode_ofTan t u)

lemma plus_reflect_plus (t : TorusAngles) (u : FullTrace) :
    plus t (reflect (plus t u)) = ofTan (TangentialTrace.projection t .positive (tan u)) :=
  (SpectralAnalysis.plus_reflect_plus t u)

lemma minus_reflect_minus (t : TorusAngles) (u : FullTrace) :
    minus t (reflect (minus t u)) = ofTan (TangentialTrace.projection t .negative (tan u)) :=
  (SpectralAnalysis.minus_reflect_minus t u)

lemma plus_reflect_sub (t : TorusAngles) (u : FullTrace) :
    plus t (reflect u) - reflect (minus t u) =
      ofTan (TangentialTrace.projection t .positive (tan u) - TangentialTrace.projection t .negative (tan u)) :=
  (SpectralAnalysis.plus_reflect_sub t u)

lemma energy_nonneg {t : TorusAngles} {u : FullTrace} (hu : minus t u = 0) :
    0 ≤ ∫ y, ⟪BoundaryFiber.boundaryHessian t u.eval y, u.eval y⟫ :=
  (SpectralAnalysis.energy_nonneg hu)

lemma energy_nonpos {t : TorusAngles} {u : FullTrace}
    (hp : TangentialTrace.projection t .positive (tan u) = 0) (hl : TangentialTrace.projection t .longitudinal (tan u) = 0) :
    (∫ y, ⟪BoundaryFiber.boundaryHessian t u.eval y, u.eval y⟫) ≤ 0 :=
  (SpectralAnalysis.energy_nonpos hp hl)

end FullTrace

end
end Yamabe.TorusCap

end OAI
