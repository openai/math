module

public import OAI.Yamabe.Gauge.AffineAction
import OAI.Yamabe.Manifolds.BundleLinearEquiv

namespace OAI

/-!
# Restriction to a linearly split invariant subspace
-/

set_option autoImplicit false

public section
noncomputable section

open Yamabe.Manifolds

namespace Yamabe.Gauge.SmoothRepresentation

variable {G E F : Type*}
  [Group G] [TopologicalSpace G] [Space G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (ρ : SmoothRepresentation G E) (π : E →L[ℝ] F) (ι : F →L[ℝ] E)
  (h : Function.LeftInverse π ι)
  (hr : ∀ (g : G) (x : F), ι (π (ρ.lin g (ι x))) = ρ.lin g (ι x))

private def restrict (g : G) : F ≃L[ℝ] F :=
  .equivOfInverse
    (π ∘L (ρ.lin g).toContinuousLinearMap ∘L ι)
    (π ∘L (ρ.lin g).symm.toContinuousLinearMap ∘L ι)
    (by
      intro x
      change π ((ρ.lin g).symm (ι (π (ρ.lin g (ι x))))) = x
      rw [hr, (ρ.lin g).symm_apply_apply, h x])
    (by
      intro x
      change π (ρ.lin g (ι (π ((ρ.lin g)⁻¹ (ι x))))) = x
      rw [← map_inv, hr, map_inv]
      rw [show (ρ.lin g)⁻¹ = (ρ.lin g).symm from rfl, (ρ.lin g).apply_symm_apply, h x])

/-- Restriction of a smooth representation. We assume the inclusion
`ι` is split (by `π`) and has invariant range. We do not require
`ker π` invariant. -/
def retract : SmoothRepresentation G F where
  lin := {
    toFun := restrict ρ π ι h hr
    map_one' := by
      apply ContinuousLinearEquiv.ext
      funext x
      change π (ρ.lin 1 (ι x)) = x
      rw [map_one]
      exact h x
    map_mul' := by
      intro g k
      apply ContinuousLinearEquiv.ext
      funext x
      change π (ρ.lin (g * k) (ι x)) = π (ρ.lin g (ι (π (ρ.lin k (ι x)))))
      rw [hr, map_mul]
      rfl
    smooth' := by
      intro g
      refine smoothWithin_cle_iff_pair.mpr ⟨?_, ?_⟩
      · exact smoothWithin_const.clm_comp ((ρ.lin.smooth.cle_coe g).smoothWithin.clm_comp smoothWithin_const)
      · exact smoothWithin_const.clm_comp ((ρ.lin.smooth.cle_symm.cle_coe g).smoothWithin.clm_comp smoothWithin_const)
  }

@[simp] theorem retract_lin_apply (g : G) (x : F) :
    (ρ.retract π ι h hr).lin g x = π (ρ.lin g (ι x)) := by rfl

end Yamabe.Gauge.SmoothRepresentation

end

end

end OAI
