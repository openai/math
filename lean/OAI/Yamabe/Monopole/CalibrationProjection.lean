module

public import OAI.Yamabe.Monopole.GaugeSDNode

namespace OAI

/-!
# Projections in the calibration formula

Two orthogonal splittings:
* `partB` + `partH`, where H consists of the nodes other than B.
* `DualityComponents.realPart` + `DualityComponents.crossPart`, the first (Kähler form) coordinate
  versus the other two.

Use `GaugeAlgebra.parts`, `DualityComponents.parts` and `DualityComponents.cuts` for the corresponding projection
pair API (add, inner_add, norm_sq_add, norm_left_le, adj_left, ...).
-/

set_option autoImplicit false

@[expose] public noncomputable section
namespace Yamabe.Monopole
open scoped RealInnerProductSpace

namespace Calibration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Complementary orthogonal projections. -/
structure OrthogonalSplitting (P Q : E →L[ℝ] E) : Prop where
  right_eq (x : E) : Q x = x - P x
  left_left (x : E) : P (P x) = P x
  adj_left (x y : E) : ⟪P x, y⟫ = ⟪x, P y⟫

namespace OrthogonalSplitting

variable {P Q : E →L[ℝ] E} (s : OrthogonalSplitting P Q)
include s

theorem adj_right (x y : E) : ⟪Q x, y⟫ = ⟪x, Q y⟫ := by
  rw [s.right_eq, s.right_eq, inner_sub_left, inner_sub_right, s.adj_left]

theorem add (x : E) : P x + Q x = x := by
  rw [s.right_eq, add_sub_cancel]

theorem right_left (x : E) : Q (P x) = 0 := by
  rw [s.right_eq, s.left_left, sub_self]

theorem left_right (x : E) : P (Q x) = 0 := by
  rw [s.right_eq, map_sub, s.left_left, sub_self]

theorem right_right (x : E) : Q (Q x) = Q x := by
  rw [s.right_eq, s.left_right, sub_zero]

theorem symm : OrthogonalSplitting Q P :=
  ⟨fun x ↦ eq_sub_iff_add_eq.mpr (s.add x), s.right_right, s.adj_right⟩

theorem inner_add (x y : E) : ⟪P x, P y⟫ + ⟪Q x, Q y⟫ = ⟪x, y⟫ := by
  rw [s.adj_left, s.adj_right, s.left_left, s.right_right, ← inner_add_right, s.add]

theorem norm_sq_add (x : E) : ‖P x‖ ^ 2 + ‖Q x‖ ^ 2 = ‖x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using s.inner_add x x

theorem norm_left_le (x : E) : ‖P x‖ ≤ ‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← s.norm_sq_add x]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem norm_right_le (x : E) : ‖Q x‖ ≤ ‖x‖ := s.symm.norm_left_le x

end OrthogonalSplitting
end Calibration

namespace GaugeAlgebra

/-- Orthogonal projection to the B node. -/
def partB : GaugeAlgebra →L[ℝ] GaugeAlgebra := node (some 1)

/-- Orthogonal projection to all nodes except B. -/
def partH : GaugeAlgebra →L[ℝ] GaugeAlgebra := ContinuousLinearMap.id ℝ _ - partB

theorem parts : Calibration.OrthogonalSplitting partB partH where
  right_eq _ := rfl
  left_left _ := by rw [partB, node_node, ite_eq_left rfl]
  adj_left := inner_node _

@[simp] theorem partB_partB (x : GaugeAlgebra) : partB (partB x) = partB x :=
  parts.left_left x
@[simp] theorem partB_partH (x : GaugeAlgebra) : partB (partH x) = 0 :=
  parts.left_right x
@[simp] theorem partH_partB (x : GaugeAlgebra) : partH (partB x) = 0 :=
  parts.right_left x
@[simp] theorem partH_partH (x : GaugeAlgebra) : partH (partH x) = partH x :=
  parts.right_right x

@[simp] theorem partB_apply (x : GaugeAlgebra) (i : Axis) :
    partB x i = if Axis.node i = some 1 then x i else 0 := rfl

@[simp] theorem partH_apply (x : GaugeAlgebra) (i : Axis) :
    partH x i = if Axis.node i = some 1 then 0 else x i := by
  rw [parts.right_eq, sub_apply, partB_apply]
  split <;> simp

end GaugeAlgebra

namespace DualityComponents

/-- Orthogonal projection to the B node. -/
def partB : DualityComponents GaugeAlgebra →L[ℝ] DualityComponents GaugeAlgebra := node (some 1)

/-- Orthogonal projection to all nodes except B. -/
def partH : DualityComponents GaugeAlgebra →L[ℝ] DualityComponents GaugeAlgebra :=
    ContinuousLinearMap.id ℝ _ - partB

theorem parts : Calibration.OrthogonalSplitting partB partH where
  right_eq _ := rfl
  left_left _ := by rw [partB, node_node, ite_eq_left rfl]
  adj_left := inner_node _

@[simp] theorem partB_partB (x : DualityComponents GaugeAlgebra) : partB (partB x) = partB x :=
  parts.left_left x
@[simp] theorem partB_partH (x : DualityComponents GaugeAlgebra) : partB (partH x) = 0 :=
  parts.left_right x
@[simp] theorem partH_partB (x : DualityComponents GaugeAlgebra) : partH (partB x) = 0 :=
  parts.right_left x
@[simp] theorem partH_partH (x : DualityComponents GaugeAlgebra) : partH (partH x) = partH x :=
  parts.right_right x

@[simp] theorem partB_apply (x : DualityComponents GaugeAlgebra) (i : Fin 3) :
    partB x i = GaugeAlgebra.partB (x i) := rfl

@[simp] theorem partH_apply (x : DualityComponents GaugeAlgebra) (i : Fin 3) :
    partH x i = GaugeAlgebra.partH (x i) := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

@[simp] theorem inner_single_left (i : Fin 3) (x : E) (y : DualityComponents E) :
    ⟪single i x, y⟫ = ⟪x, y i⟫ := by
  rw [inner_eq_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [h]
  · simp

@[simp] theorem inner_single_right (i : Fin 3) (x : DualityComponents E) (y : E) :
    ⟪x, single i y⟫ = ⟪x i, y⟫ := by
  rw [real_inner_comm, inner_single_left, real_inner_comm]

@[simp] theorem norm_single (i : Fin 3) (x : E) :
    ‖single i x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, inner_single_left, single_apply, ite_eq_left rfl,
    ← norm_eq_sqrt_real_inner]

/-- Projection to the first coordinate. -/
def realPart : DualityComponents E →L[ℝ] DualityComponents E := (single 0).comp (proj 0)

/-- Projection to the second and third coordinates. -/
def crossPart : DualityComponents E →L[ℝ] DualityComponents E := ContinuousLinearMap.id ℝ _ - realPart

theorem realPart_eq (x : DualityComponents E) : realPart x = single 0 (x 0) := rfl

@[simp] theorem realPart_apply (x : DualityComponents E) (i : Fin 3) :
    realPart x i = if i = 0 then x i else 0 := by
  rw [realPart_eq, single_apply]
  split
  · subst i; rfl
  · rfl

theorem cuts : Calibration.OrthogonalSplitting realPart (crossPart (E := E)) where
  right_eq _ := rfl
  left_left x := by rw [realPart_eq, realPart_apply, ite_eq_left rfl, realPart_eq]
  adj_left x y := by rw [realPart_eq, realPart_eq, inner_single_left, inner_single_right]

@[simp] theorem realPart_realPart (x : DualityComponents E) : realPart (realPart x) = realPart x :=
  cuts.left_left x
@[simp] theorem realPart_crossPart (x : DualityComponents E) : realPart (crossPart x) = 0 :=
  cuts.left_right x
@[simp] theorem crossPart_realPart (x : DualityComponents E) : crossPart (realPart x) = 0 :=
  cuts.right_left x
@[simp] theorem crossPart_crossPart (x : DualityComponents E) : crossPart (crossPart x) = crossPart x :=
  cuts.right_right x

@[simp] theorem crossPart_apply (x : DualityComponents E) (i : Fin 3) :
    crossPart x i = if i = 0 then 0 else x i := by
  rw [cuts.right_eq, sub_apply, realPart_apply]
  split <;> simp

@[simp] theorem norm_realPart (x : DualityComponents E) : ‖realPart x‖ = ‖x 0‖ := by
  rw [realPart_eq, norm_single]

theorem cut_inner_add (x y : DualityComponents E) :
    ⟪x 0, y 0⟫ + ⟪crossPart x, crossPart y⟫ = ⟪x, y⟫ := by
  conv_rhs => rw [← cuts.inner_add, realPart_eq, inner_single_left,
    realPart_apply, ite_eq_left rfl]

theorem cut_norm_sq_add (x : DualityComponents E) :
    ‖x 0‖ ^ 2 + ‖crossPart x‖ ^ 2 = ‖x‖ ^ 2 := by
  simpa only [norm_realPart] using cuts.norm_sq_add x

@[simp] theorem realPart_single_zero (x : E) :
    realPart (single 0 x) = single 0 x := by
  rw [realPart_eq, single_apply, ite_eq_left rfl]

@[simp] theorem crossPart_single_zero (x : E) : crossPart (single 0 x) = 0 := by
  rw [cuts.right_eq, realPart_single_zero, sub_self]

/-- Rescale the second and third coordinates. -/
def up (h : ℝ) : DualityComponents E →L[ℝ] DualityComponents E := realPart + h • crossPart

theorem up_eq (h : ℝ) (x : DualityComponents E) : up h x = realPart x + h • crossPart x := rfl

@[simp] theorem up_apply (h : ℝ) (x : DualityComponents E) (i : Fin 3) :
    up h x i = if i = 0 then x i else h • x i := by
  simp only [up_eq, add_apply, smul_apply, realPart_apply, crossPart_apply]
  split <;> simp

theorem adj_up (h : ℝ) (x y : DualityComponents E) : ⟪up h x, y⟫ = ⟪x, up h y⟫ := by
  rw [up_eq, up_eq, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, cuts.adj_left, cuts.adj_right]

@[simp] theorem realPart_up (h : ℝ) (x : DualityComponents E) : realPart (up h x) = realPart x := by
  simp [up_eq]

@[simp] theorem crossPart_up (h : ℝ) (x : DualityComponents E) :
    crossPart (up h x) = h • crossPart x := by
  simp [up_eq]

@[simp] theorem up_single_zero (h : ℝ) (x : E) : up h (single 0 x) = single 0 x := by
  simp [up_eq]

theorem norm_up_sq (h : ℝ) (x : DualityComponents E) :
    ‖up h x‖ ^ 2 = ‖x 0‖ ^ 2 + h ^ 2 * ‖crossPart x‖ ^ 2 := by
  rw [← cut_norm_sq_add, up_apply, ite_eq_left rfl, crossPart_up, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]

theorem inner_up_left (h : ℝ) (x y : DualityComponents E) :
    ⟪up h x, y⟫ = ⟪x 0, y 0⟫ + h * ⟪crossPart x, crossPart y⟫ := by
  rw [← cut_inner_add, up_apply, ite_eq_left rfl, crossPart_up, real_inner_smul_left]

@[simp] theorem partB_single (i : Fin 3) (x : GaugeAlgebra) :
    partB (single i x) = single i (GaugeAlgebra.partB x) := by
  apply DualityComponents.ext
  intro j
  by_cases h : j = i <;> simp [h]

theorem partB_realPart (x : DualityComponents GaugeAlgebra) :
    partB (realPart x) = realPart (partB x) := by
  simp [realPart_eq]

theorem partB_crossPart (x : DualityComponents GaugeAlgebra) :
    partB (crossPart x) = crossPart (partB x) := by
  rw [cuts.right_eq, map_sub, partB_realPart, cuts.right_eq]

theorem partB_up (h : ℝ) (x : DualityComponents GaugeAlgebra) :
    partB (up h x) = up h (partB x) := by
  rw [up_eq, up_eq, map_add, map_smul, partB_realPart, partB_crossPart]

@[simp] theorem partH_single (i : Fin 3) (x : GaugeAlgebra) :
    partH (single i x) = single i (GaugeAlgebra.partH x) := by
  apply DualityComponents.ext
  intro j
  by_cases h : j = i <;> simp [h]

theorem partH_realPart (x : DualityComponents GaugeAlgebra) :
    partH (realPart x) = realPart (partH x) := by
  simp [realPart_eq]

theorem partH_crossPart (x : DualityComponents GaugeAlgebra) :
    partH (crossPart x) = crossPart (partH x) := by
  rw [cuts.right_eq, map_sub, partH_realPart, cuts.right_eq]

theorem partH_up (h : ℝ) (x : DualityComponents GaugeAlgebra) :
    partH (up h x) = up h (partH x) := by
  rw [up_eq, up_eq, map_add, map_smul, partH_realPart, partH_crossPart]

end DualityComponents
end Yamabe.Monopole

end

end OAI
