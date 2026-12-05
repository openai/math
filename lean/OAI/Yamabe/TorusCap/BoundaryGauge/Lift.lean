module
public import OAI.Yamabe.TorusCap.BoundaryGauge.TraceOps
public import OAI.Yamabe.Gauge.AffineAction
import OAI.Yamabe.TorusCap.BoundaryGauge.Functional
import OAI.Yamabe.Manifolds.BundleLinearEquiv
import OAI.Yamabe.Manifolds.Smooth.LinearMaps

namespace OAI

/-!
Building a compact-linearized representation on tangential traces from a
pointwise representation.
-/

set_option maxSynthPendingDepth 8

public section
noncomputable section
namespace Yamabe.TorusCap.BoundaryGauge

open Yamabe Manifolds Monopole Gauge
open scoped Yamabe.NormedInstances

variable {G : Type} [Group G] [TopologicalSpace G] [Space G]

private theorem rep_of_clm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : G → E →L[ℝ] E)
    (hA : Smooth ⊤ A) (h1 : ∀ x, A 1 x = x) (hm : ∀ g h x, A (g*h) x = A g (A h x)) :
    ∃ ρ : SmoothRepresentation G E, ∀ g x, ρ.lin g x = A g x := by
  let e (g : G) : E ≃L[ℝ] E := {
    toLinearMap := (A g).toLinearMap
    invFun := A g⁻¹
    left_inv := fun x => show A g⁻¹ (A g x) = x by rw [← hm, inv_mul_cancel, h1]
    right_inv := fun x => show A g (A g⁻¹ x) = x by rw [← hm, mul_inv_cancel, h1]
    continuous_toFun := (A g).continuous
    continuous_invFun := (A g⁻¹).continuous }
  exact ⟨⟨{
    toFun := e
    map_one' := by ext x; exact h1 x
    map_mul' := by intro g h; ext x; exact hm g h x
    smooth' := (smooth_cle_iff (e := e)).mpr hA
  }⟩, fun _ _ => rfl⟩

variable [LieGroup G]

theorem lift_rep (R : G → Tor3 → TangentialFiber → TangentialFiber)
    (h1 : ∀ y v, R 1 y v = v) (hm : ∀ g h y v, R (g*h) y v = R g y (R h y v))
    (T : G → GaugeOrderTrace (TangentialFiber →L[ℝ] TangentialFiber)) (hT : Smooth ⊤ T)
    (he : ∀ g y v, (T g).eval y v = R g y v) :
    ∃ ρ : SmoothRepresentation G TangentialTrace, ρ.CompactDerivative ∧ ∀ g u y, ρ.lin g u y = R g y (u y) := by
  let A g := TraceOps.lin (TraceOps.lower (T g))
  have ha g u y : A g u y = R g y (u y) := by
    unfold A
    rw [TraceOps.lin_apply, TraceOps.eval_lower, he]
  obtain ⟨ρ, hρ⟩ := rep_of_clm A ((hT.clm _).clm _)
    (fun u => TangentialTrace.ext fun y => by rw [ha, h1])
    (fun g h u => TangentialTrace.ext fun y => by rw [ha, ha, ha, hm])
  refine ⟨ρ, fun u => ?_, fun g u y => by rw [hρ, ha]⟩
  unfold SmoothRepresentation.d
  have hd := (smooth_iff.mp (hT.comp (Lie.smooth_exp G))).differentiable (by simp) 0
  exact compact_fderiv TraceOps.lower (T ∘ Lie.exp G) (TraceOps.lin.flip u)
    TraceOps.compact_lower hd (fun _ => hρ _ u)

end Yamabe.TorusCap.BoundaryGauge

end

end

end OAI
