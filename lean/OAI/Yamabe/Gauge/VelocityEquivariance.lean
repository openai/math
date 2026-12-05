module

public import OAI.Yamabe.Gauge.ActionOperations
public import OAI.Yamabe.Manifolds.Lie.Adjoint
public import OAI.Yamabe.Manifolds.SmoothGroupHom.Representation
import OAI.Yamabe.Manifolds.SmoothGroupHom.RepresentationDerivative

namespace OAI

/-!
# Equivariance of velocities
-/

@[expose] public section
noncomputable section
open Yamabe.Manifolds Set Filter Topology

namespace Yamabe.Gauge

open scoped Yamabe.NormedInstances

variable {G E : Type*} [Group G] [TopologicalSpace G] [Space G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable (ρ : SmoothRepresentation G E)

namespace SmoothRepresentation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (σ : SmoothRepresentation G F)

def operator : SmoothRepresentation G (E →L[ℝ] F) where
  lin := ρ.lin.arrowGL σ.lin

theorem clm_lin (g : G) :
    (ρ.operator σ).lin g = (ρ.lin g).arrowCongr (σ.lin g) := rfl

@[simp]
theorem clm_lin_apply (g : G) (T : E →L[ℝ] F) (x : E) :
    (ρ.operator σ).lin g T x = σ.lin g (T ((ρ.lin g).symm x)) := rfl

end SmoothRepresentation

variable [LieGroup G]

theorem AffineAction.velocity_act (a : AffineAction G E) (g : G) (x : E) (ξ : Lie G) :
    a.velocity (a.act g x) (Lie.Ad G g ξ) = a.lin g (a.velocity x ξ) := by
  apply (a.hasDerivAt_exp_smul _ _).unique
  simp only [← map_smul, Lie.exp_Ad, a.mul_act, a.inv_act_act]
  exact (a.hasFDerivAt_act g _).comp_hasDerivAt 0 (a.hasDerivAt_exp_smul x ξ)

theorem SmoothRepresentation.d_lin (g : G) (x : E) (ξ : Lie G) :
    ρ.d (ρ.lin g x) (Lie.Ad G g ξ) = ρ.lin g (ρ.d x ξ) := by
  simpa using ρ.toAffineAction.velocity_act g x ξ

theorem SmoothRepresentation.d_apply [CompleteSpace E] (x : E) (ξ : Lie G) :
    ρ.d x ξ = ρ.lin.dLie ξ x := by
  rw [← ρ.dL_apply, ← ρ.hasFDerivAt_lin.unique ρ.lin.hasFDerivAt_expGL]
  rfl

end Yamabe.Gauge

end

end

end OAI
