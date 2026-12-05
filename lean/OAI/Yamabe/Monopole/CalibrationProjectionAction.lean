module

public import OAI.Yamabe.Monopole.CalibrationProjection
public import OAI.Yamabe.Monopole.DualityRepresentations
public import OAI.Yamabe.Monopole.GaugeAdjointIdentities

namespace OAI

/-!
# Spin covariance of the calibration projections

On self-dual components triples the diagonal subgroup preserves the first coordinate,
and j negates it. Record the resulting commutations, also for
changes in coefficient space.
-/

set_option autoImplicit false

public section
namespace Yamabe.Monopole.DualityComponents

variable {E : Type*} [NormedAddCommGroup E]

section

variable [NormedSpace ℝ E]

theorem mapG_single (g : E ≃L[ℝ] E) (i : Fin 3) (x : E) :
    mapG g (single i x) = single i (g x) := by
  ext j
  by_cases h : j = i <;> simp [h]

private theorem single_eq (i : Fin 3) (x : E) :
    single i x = pureTensor (unitVec i) x := by
  ext j
  by_cases h : j = i <;> simp [h]

private theorem axis : axes (unitVec 0) = ImaginaryQuaternion.Z := by
  ext i
  fin_cases i <;> simp [ImaginaryQuaternion.Z]

private theorem diag_axis (z : Circle) :
    spinMat (Sp1.diag z) (unitVec 0) = unitVec 0 := by
  apply axes.injective
  rw [axes_spinMat, axis, Sp1.ad_eq_iff]
  ext <;> simp [ImaginaryQuaternion.Z]

private theorem j_axis :
    spinMat Sp1.j (unitVec 0) = -unitVec 0 := by
  apply axes.injective
  rw [axes_spinMat, map_neg, axis, Sp1.ad_j_Z]

theorem spin_diag_single_zero (z : Circle) (x : E) :
    spin (Sp1.diag z) (single 0 x) = single 0 x := by
  rw [single_eq, spin_pure, diag_axis]

theorem spin_diag_zero (z : Circle) (x : DualityComponents E) :
    spin (Sp1.diag z) x 0 = x 0 := by
  simpa only [diag_axis, dot_unitVec] using dot_spinMat (Sp1.diag z) x (unitVec 0)

theorem spin_j_single_zero (x : E) :
    spin Sp1.j (single 0 x) = -single 0 x := by
  rw [single_eq, spin_pure, j_axis]
  ext i
  simp

theorem spin_j_zero (x : DualityComponents E) :
    spin Sp1.j x 0 = -x 0 := by
  apply neg_eq_iff_eq_neg.mp
  simpa only [j_axis, map_neg, dot_unitVec] using dot_spinMat Sp1.j x (unitVec 0)

end

variable [InnerProductSpace ℝ E]

theorem realPart_mapG (g : E ≃L[ℝ] E) (x : DualityComponents E) :
    realPart (mapG g x) = mapG g (realPart x) := by
  rw [realPart_eq, realPart_eq, mapG_coord, mapG_single]

theorem crossPart_mapG (g : E ≃L[ℝ] E) (x : DualityComponents E) :
    crossPart (mapG g x) = mapG g (crossPart x) := by
  rw [cuts.right_eq, cuts.right_eq, realPart_mapG, map_sub]

theorem up_mapG (h : ℝ) (g : E ≃L[ℝ] E) (x : DualityComponents E) :
    up h (mapG g x) = mapG g (up h x) := by
  rw [up_eq, up_eq, realPart_mapG, crossPart_mapG, map_add, map_smul]

theorem partB_spin (g : Sp1) (x : DualityComponents GaugeAlgebra) :
    partB (spin g x) = spin g (partB x) :=
  mapL_spin GaugeAlgebra.partB g x

theorem partH_spin (g : Sp1) (x : DualityComponents GaugeAlgebra) :
    partH (spin g x) = spin g (partH x) := by
  rw [parts.right_eq, parts.right_eq, partB_spin, map_sub]

theorem realPart_spin_diag (z : Circle) (x : DualityComponents E) :
    realPart (spin (Sp1.diag z) x) = spin (Sp1.diag z) (realPart x) := by
  rw [realPart_eq, realPart_eq, spin_diag_zero, spin_diag_single_zero]

theorem crossPart_spin_diag (z : Circle) (x : DualityComponents E) :
    crossPart (spin (Sp1.diag z) x) = spin (Sp1.diag z) (crossPart x) := by
  rw [cuts.right_eq, cuts.right_eq, realPart_spin_diag, map_sub]

theorem up_spin_diag (h : ℝ) (z : Circle) (x : DualityComponents E) :
    up h (spin (Sp1.diag z) x) = spin (Sp1.diag z) (up h x) := by
  rw [up_eq, up_eq, realPart_spin_diag, crossPart_spin_diag, map_add, map_smul]

theorem realPart_spin_j (x : DualityComponents E) :
    realPart (spin Sp1.j x) = spin Sp1.j (realPart x) := by
  rw [realPart_eq, realPart_eq, spin_j_zero, spin_j_single_zero, map_neg]

theorem crossPart_spin_j (x : DualityComponents E) :
    crossPart (spin Sp1.j x) = spin Sp1.j (crossPart x) := by
  rw [cuts.right_eq, cuts.right_eq, realPart_spin_j, map_sub]

theorem up_spin_j (h : ℝ) (x : DualityComponents E) :
    up h (spin Sp1.j x) = spin Sp1.j (up h x) := by
  rw [up_eq, up_eq, realPart_spin_j, crossPart_spin_j, map_add, map_smul]

end Yamabe.Monopole.DualityComponents

end
end OAI

namespace OAI

/-!
# Equivariance of the calibration projections

This module adds commutations with the lifted adjoint action.
-/

set_option autoImplicit false

public section
namespace Yamabe.Monopole

namespace GaugeAlgebra

theorem partB_adLift (g : CoveringGaugeGroup) (x : GaugeAlgebra) :
    partB (CoveringGaugeGroup.ad g x) = CoveringGaugeGroup.ad g (partB x) :=
  CoveringGaugeGroup.node_ad g _ x

theorem partH_adLift (g : CoveringGaugeGroup) (x : GaugeAlgebra) :
    partH (CoveringGaugeGroup.ad g x) = CoveringGaugeGroup.ad g (partH x) := by
  rw [parts.right_eq, parts.right_eq, partB_adLift, map_sub]

end GaugeAlgebra

namespace DualityComponents

theorem partB_adLift (g : CoveringGaugeGroup) (x : DualityComponents GaugeAlgebra) :
    partB (mapG (CoveringGaugeGroup.ad g) x) = mapG (CoveringGaugeGroup.ad g) (partB x) :=
  DualityComponents.ext fun i ↦ GaugeAlgebra.partB_adLift g (x i)

theorem partH_adLift (g : CoveringGaugeGroup) (x : DualityComponents GaugeAlgebra) :
    partH (mapG (CoveringGaugeGroup.ad g) x) = mapG (CoveringGaugeGroup.ad g) (partH x) :=
  DualityComponents.ext fun i ↦ GaugeAlgebra.partH_adLift g (x i)

end DualityComponents
end Yamabe.Monopole

end

end OAI
