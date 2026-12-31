module

public import OAI.NumberTheory.Langlands.Profile.Basic
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-! Transporting profiles with scale. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Filter _root_.MeasureTheory
open scoped Topology ENNReal NNReal

namespace Profile

open TimeGroup

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [Group G]
  [IsTopologicalGroup G] [BorelSpace G]

/-- Move `x` to `z * x`, dividing age by `scale z`. -/
def zoom (f : Profile G) (z : TimeGroup G) : Profile G :=
  let c : ℝ≥0 := ⟨(scale z)⁻¹, inv_nonneg.mpr (scale_pos z).le⟩
  c • f.left z

/-- Move `x` to `x⁻¹`, multiplying age by `scale x`. -/
def dual (f : Profile G) : Profile G := (f.weight 1).check

variable (f g : Profile G) (z w x : TimeGroup G)

theorem zoom_apply : f.zoom z x = f (z⁻¹ * x) / scale z := by
  rw [div_eq_inv_mul]; rfl

@[simp] theorem zoom_apply_mul : f.zoom z (z * x) = f x / scale z := by
  rw [zoom_apply, inv_mul_cancel_left]

theorem dual_apply : f.dual x = f x⁻¹ / scale x := by
  rw [dual, check_apply, weight_apply, one_mul, ← scale, scale_inv, div_eq_inv_mul]

@[simp] theorem dual_apply_inv : f.dual x⁻¹ = scale x * f x := by
  rw [dual_apply, inv_inv, scale_inv, div_eq_inv_mul, inv_inv]

@[simp] theorem dual_dual : f.dual.dual = f := by
  ext x
  rw [dual_apply, dual_apply_inv, mul_div_cancel_left₀ _ (scale_ne_zero _)]

@[simp] theorem zoom_one : f.zoom 1 = f := by ext; simp [zoom_apply]

@[simp] theorem zoom_zoom : (f.zoom z).zoom w = f.zoom (w * z) := by
  ext x
  rw [zoom_apply, zoom_apply, zoom_apply, scale_mul, div_div, mul_comm (scale z)]
  rw [mul_inv_rev, mul_assoc]

theorem zoom_right : (f.right w).zoom z = (f.zoom z).right w := by
  ext x
  simp [zoom_apply, mul_assoc]

theorem dual_zoom : (f.zoom z).dual = f.dual.right z⁻¹ := by
  ext x
  rw [dual_apply, zoom_apply, right_apply, dual_apply, inv_inv, mul_inv_rev, scale_mul,
    div_div, mul_comm (scale z)]

theorem dual_right : (f.right z).dual = f.dual.zoom z⁻¹ := by
  have h := dual_dual (f.dual.zoom z⁻¹)
  rwa [dual_zoom, dual_dual, inv_inv] at h

@[simp] theorem zoom_zero : (0 : Profile G).zoom z = 0 := by ext; simp [zoom_apply]

@[simp] theorem zoom_smul (c : ℝ≥0) : (c • f).zoom z = c • f.zoom z := by
  ext; simp [zoom_apply, mul_div_assoc]

@[simp] theorem zoom_add : (f + g).zoom z = f.zoom z + g.zoom z := by
  ext
  rw [zoom_apply, add_apply, add_apply, zoom_apply, zoom_apply,
    add_div]

@[simp] theorem zoom_sup : (f ⊔ g).zoom z = f.zoom z ⊔ g.zoom z := by
  ext
  rw [zoom_apply, sup_apply, sup_apply, zoom_apply, zoom_apply,
    max_div_div_right (scale_pos _).le]

@[simp] theorem zoom_inf : (f ⊓ g).zoom z = f.zoom z ⊓ g.zoom z := by
  ext
  rw [zoom_apply, inf_apply, inf_apply, zoom_apply, zoom_apply,
    min_div_div_right (scale_pos _).le]

@[simp] theorem zoom_sub : (f - g).zoom z = f.zoom z - g.zoom z := by
  ext
  rw [zoom_apply, sub_apply, sub_apply, zoom_apply, zoom_apply,
    ← max_div_div_right (scale_pos _).le,
    zero_div, sub_div]

@[simp] theorem dual_zero : (0 : Profile G).dual = 0 := by ext; simp [dual_apply]

@[simp] theorem dual_smul (c : ℝ≥0) : (c • f).dual = c • f.dual := by
  ext; simp [dual_apply, mul_div_assoc]

@[simp] theorem dual_add : (f + g).dual = f.dual + g.dual := by
  ext
  rw [dual_apply, add_apply, add_apply, dual_apply, dual_apply,
    add_div]

@[simp] theorem dual_sup : (f ⊔ g).dual = f.dual ⊔ g.dual := by
  ext
  rw [dual_apply, sup_apply, sup_apply, dual_apply, dual_apply,
    max_div_div_right (scale_pos _).le]

@[simp] theorem dual_inf : (f ⊓ g).dual = f.dual ⊓ g.dual := by
  ext
  rw [dual_apply, inf_apply, inf_apply, dual_apply, dual_apply,
    min_div_div_right (scale_pos _).le]

@[simp] theorem dual_sub : (f - g).dual = f.dual - g.dual := by
  ext
  rw [dual_apply, sub_apply, sub_apply, dual_apply, dual_apply,
    ← max_div_div_right (scale_pos _).le,
    zero_div, sub_div]

@[simp] theorem zoom_le_zoom_iff : f.zoom z ≤ g.zoom z ↔ f ≤ g := by
  have inj : Function.Injective (fun f : Profile G ↦ f.zoom z) := fun f g h ↦ by
    simpa using congrArg (·.zoom z⁻¹) h
  rw [← sup_eq_right, ← zoom_sup, inj.eq_iff, sup_eq_right]

@[simp] theorem dual_le_dual_iff : f.dual ≤ g.dual ↔ f ≤ g := by
  have inj : Function.Injective (dual (G := G)) := fun _ _ h ↦ by simpa using congrArg dual h
  rw [← sup_eq_right, ← dual_sup, inj.eq_iff, sup_eq_right]

end Profile

end OAI.NumberTheory.Langlands
