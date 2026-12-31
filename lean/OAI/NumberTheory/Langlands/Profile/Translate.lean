module

public import OAI.NumberTheory.Langlands.Profile.Weight

/-! Translations and inversion on profiles. -/

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped NNReal Pointwise

namespace OAI.NumberTheory.Langlands.Profile

open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G]

section
variable (f g : Profile G) (z y : TimeGroup G)

@[simp] theorem left_one : f.left 1 = f := by ext; simp

@[simp] theorem right_one : f.right 1 = f := by ext; simp

theorem left_mul : f.left (z * y) = (f.left y).left z := by ext; simp [mul_assoc]

theorem right_mul : f.right (z * y) = (f.right z).right y := by ext; simp [mul_assoc]

theorem left_right : (f.left z).right y = (f.right y).left z := by ext; simp [mul_assoc]

theorem check_left : (f.left z).check = f.check.right z⁻¹ := by ext; simp

theorem check_right : (f.right z).check = f.check.left z⁻¹ := by ext; simp

@[simp] theorem check_check : f.check.check = f := by ext; simp

@[simp] theorem left_zero : (0 : Profile G).left z = 0 := rfl

@[simp] theorem left_add : (f + g).left z = f.left z + g.left z := rfl

@[simp] theorem left_sub : (f - g).left z = f.left z - g.left z := rfl

@[simp] theorem left_sup : (f ⊔ g).left z = f.left z ⊔ g.left z := rfl

@[simp] theorem left_inf : (f ⊓ g).left z = f.left z ⊓ g.left z := rfl

@[simp] theorem left_smul (c : ℝ≥0) : (c • f).left z = c • f.left z := rfl

@[simp] theorem left_inv_cancel : (f.left z).left z⁻¹ = f := by simp [← left_mul]

@[simp] theorem left_inv_cancel' : (f.left z⁻¹).left z = f := by simp [← left_mul]

@[gcongr] theorem left_mono {f g : Profile G} (h : f ≤ g) : f.left z ≤ g.left z :=
  fun _ ↦ h _

@[simp] theorem left_le_left_iff : f.left z ≤ g.left z ↔ f ≤ g :=
  ⟨fun h ↦ by simpa using left_mono z⁻¹ h, left_mono z⟩

def leftOrderIso (z : TimeGroup G) : Profile G ≃o Profile G where
  toFun f := f.left z
  invFun f := f.left z⁻¹
  left_inv f := by simp
  right_inv f := by simp
  map_rel_iff' := left_le_left_iff ..

@[simp] theorem right_zero : (0 : Profile G).right z = 0 := rfl

@[simp] theorem right_add : (f + g).right z = f.right z + g.right z := rfl

@[simp] theorem right_sub : (f - g).right z = f.right z - g.right z := rfl

@[simp] theorem right_sup : (f ⊔ g).right z = f.right z ⊔ g.right z := rfl

@[simp] theorem right_inf : (f ⊓ g).right z = f.right z ⊓ g.right z := rfl

@[simp] theorem right_smul (c : ℝ≥0) : (c • f).right z = c • f.right z := rfl

@[simp] theorem right_inv_cancel : (f.right z).right z⁻¹ = f := by simp [← right_mul]

@[simp] theorem right_inv_cancel' : (f.right z⁻¹).right z = f := by simp [← right_mul]

@[gcongr] theorem right_mono {f g : Profile G} (h : f ≤ g) : f.right z ≤ g.right z :=
  fun _ ↦ h _

@[simp] theorem right_le_right_iff : f.right z ≤ g.right z ↔ f ≤ g :=
  ⟨fun h ↦ by simpa using right_mono z⁻¹ h, right_mono z⟩

def rightOrderIso (z : TimeGroup G) : Profile G ≃o Profile G where
  toFun f := f.right z
  invFun f := f.right z⁻¹
  left_inv f := by simp
  right_inv f := by simp
  map_rel_iff' := right_le_right_iff ..

@[simp] theorem check_zero : (0 : Profile G).check = 0 := rfl

@[simp] theorem check_add : (f + g).check = f.check + g.check := rfl

@[simp] theorem check_sub : (f - g).check = f.check - g.check := rfl

@[simp] theorem check_sup : (f ⊔ g).check = f.check ⊔ g.check := rfl

@[simp] theorem check_inf : (f ⊓ g).check = f.check ⊓ g.check := rfl

@[simp] theorem check_smul (c : ℝ≥0) : (c • f).check = c • f.check := rfl

@[gcongr] theorem check_mono {f g : Profile G} (h : f ≤ g) : f.check ≤ g.check :=
  fun _ ↦ h _

@[simp] theorem check_le_check_iff : f.check ≤ g.check ↔ f ≤ g :=
  ⟨fun h ↦ by simpa using check_mono h, check_mono⟩

def checkOrderIso : Profile G ≃o Profile G where
  toFun f := f.check
  invFun f := f.check
  left_inv f := by simp
  right_inv f := by simp
  map_rel_iff' := check_le_check_iff ..

theorem support_left : support (f.left z) = (z⁻¹ * ·) ⁻¹' support f := rfl

theorem support_right : support (f.right z) = (· * z⁻¹) ⁻¹' support f := rfl

theorem support_check : support f.check = (support f)⁻¹ := rfl

theorem tsupport_left : tsupport (f.left z) = (z⁻¹ * ·) ⁻¹' tsupport f :=
  tsupport_comp_eq_preimage f (Homeomorph.mulLeft z⁻¹)

theorem tsupport_right : tsupport (f.right z) = (· * z⁻¹) ⁻¹' tsupport f :=
  tsupport_comp_eq_preimage f (Homeomorph.mulRight z⁻¹)

theorem tsupport_check : tsupport f.check = (tsupport f)⁻¹ :=
  tsupport_comp_eq_preimage f (Homeomorph.inv _)

theorem weight_left (s : ℝ) :
    (f.left z).weight s = (Real.exp (s * z.1.toAdd)).toNNReal • (f.weight s).left z := by
  ext x
  rw [smul_apply, weight_apply, left_apply, left_apply, weight_apply,
    Real.coe_toNNReal _ (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add, ← mul_add]
  simp

theorem weight_right (s : ℝ) :
    (f.right z).weight s = (Real.exp (s * z.1.toAdd)).toNNReal • (f.weight s).right z := by
  ext x
  rw [smul_apply, weight_apply, right_apply, right_apply, weight_apply,
    Real.coe_toNNReal _ (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add, ← mul_add]
  simp

theorem weight_check (s : ℝ) : f.check.weight s = (f.weight (-s)).check := by ext; simp

end

variable [CompactSpace G] (f g : Profile G) (z : TimeGroup G)

@[simp] theorem mass_left : (f.left z).mass = f.mass :=
  integral_mul_left_eq_self _ _

@[simp] theorem mass_right : (f.right z).mass = f.mass :=
  integral_mul_right_eq_self _ _

@[simp] theorem mass_check : f.check.mass = f.mass :=
  integral_inv_eq_self _ _

@[simp] theorem moment_left : (f.left z).moment = Real.exp z.1.toAdd * f.moment := by
  rw [moment_eq_mass_weight, weight_left, mass_smul, mass_left, one_mul,
    Real.coe_toNNReal _ (Real.exp_pos _).le, ← moment_eq_mass_weight]

@[simp] theorem moment_right : (f.right z).moment = Real.exp z.1.toAdd * f.moment := by
  rw [moment_eq_mass_weight, weight_right, mass_smul, mass_right, one_mul,
    Real.coe_toNNReal _ (Real.exp_pos _).le, ← moment_eq_mass_weight]

theorem moment_check : f.check.moment = (f.weight (-1)).mass := by
  rw [moment_eq_mass_weight, weight_check, mass_check]

@[simp] theorem dist_left : dist (f.left z) (g.left z) = dist f g := by
  simp only [dist_eq_mass_sub_add, ← left_sub, mass_left]

@[simp] theorem dist_right : dist (f.right z) (g.right z) = dist f g := by
  simp only [dist_eq_mass_sub_add, ← right_sub, mass_right]

@[simp] theorem dist_check : dist f.check g.check = dist f g := by
  simp only [dist_eq_mass_sub_add, ← check_sub, mass_check]

theorem isometry_left : Isometry (fun f : Profile G ↦ f.left z) :=
  Isometry.of_dist_eq fun _ _ ↦ dist_left ..

theorem isometry_right : Isometry (fun f : Profile G ↦ f.right z) :=
  Isometry.of_dist_eq fun _ _ ↦ dist_right ..

theorem isometry_check : Isometry (check (G := G)) :=
  Isometry.of_dist_eq dist_check

@[fun_prop] theorem continuous_check : Continuous (check (G := G)) :=
  isometry_check.continuous

end OAI.NumberTheory.Langlands.Profile
