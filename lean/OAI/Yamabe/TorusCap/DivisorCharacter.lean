module

public import OAI.Yamabe.Gauge.AffineAction
public import OAI.Yamabe.Monopole.QuaternionGroup
public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups
import OAI.Yamabe.Manifolds.BundleLinearEquiv

namespace OAI

/-!
# Character representations
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open Yamabe.Manifolds Yamabe.Gauge

namespace Yamabe.TorusCap

/-- Standard complex line over the circle. -/
def circleHom : Circle →G (ℂ ≃L[ℝ] ℂ) where
  toMonoidHom := ContinuousLinearEquiv.smulLeft
  smooth' := by
    apply smooth_cle_iff.mpr
    exact (smooth_iff.mpr (ContinuousLinearMap.mul ℝ ℂ).contDiff).comp Monopole.CircleLie.smooth_coe

variable {G : Type} [Group G] [TopologicalSpace G] [Space G]

def characterRepresentation (χ : G →G Circle) : SmoothRepresentation G ℂ :=
  ⟨circleHom.comp χ⟩

@[simp]
theorem characterRepresentation_lin (χ : G →G Circle) (g : G) (z : ℂ) :
    (characterRepresentation χ).lin g z = (χ g : ℂ) * z := rfl

variable {ι : Type} [Fintype ι]

def diagonalRepresentation (χ : ι → G →G Circle) : SmoothRepresentation G (ι → ℂ) where
  lin := {
    toFun g := ContinuousLinearEquiv.piCongrRight (fun i => (characterRepresentation (χ i)).lin g)
    map_one' := by
      ext z i
      change (characterRepresentation (χ i)).lin 1 (z i) = z i
      rw [map_one]; rfl
    map_mul' g h := by
      ext z i
      change (characterRepresentation (χ i)).lin (g * h) (z i) = _
      rw [map_mul]; rfl
    smooth' := by
      apply smooth_cle_iff.mpr
      have h : Smooth ⊤ (fun g i => (χ i g : ℂ)) :=
        smooth_pi.mpr fun i => Monopole.CircleLie.smooth_coe.comp (χ i).smooth
      exact (smooth_iff.mpr (ContinuousLinearMap.mul ℝ (ι → ℂ)).contDiff).comp h
  }

@[simp]
theorem diagonalRepresentation_lin (χ : ι → G →G Circle) (g : G) (z : ι → ℂ) (i : ι) :
    (diagonalRepresentation χ).lin g z i = (χ i g : ℂ) * z i := rfl

end Yamabe.TorusCap

end

end

end OAI
