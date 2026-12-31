module

public import OAI.NumberTheory.Langlands.Probe.Model
import OAI.NumberTheory.Langlands.Probe.Angles

/-!
# Zooming parameters

A rational affine coordinate change, covariant on widths and contravariant on
pricing parameters.
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

/-- Positive axiswise affine map. -/
@[ext] structure Zoom (ι : Type) where
  step : ι → ℚ
  origin : ι → ℚ
  pos : ∀ i, 0 < step i

namespace Zoom

variable {ι : Type} (u v : Zoom ι)

/-- Widths in the new system to widths in the old system. -/
def level (x : ι → ℚ) : ι → ℚ := fun i => u.step i * x i + u.origin i

/-- Integer levels after zoom, as widths in the old system. -/
def index (j : ι → ℤ) : ι → ℚ := u.level (fun i => j i)

/-- Parameter in the old system to parameter in the new. -/
def param (z : ι → ℂ) : ι → ℂ := fun i => (z i + u.origin i) / u.step i

/-- Identity. -/
def refl (ι : Type) : Zoom ι := ⟨1, 0, fun _ => one_pos⟩

/-- Composition in level direction. -/
def trans : Zoom ι :=
  ⟨v.step * u.step, v.level u.origin, fun i => mul_pos (v.pos i) (u.pos i)⟩

/-- Inverse. -/
def symm : Zoom ι := ⟨u.step⁻¹, -u.origin / u.step, fun i => inv_pos.mpr (u.pos i)⟩

lemma level_apply (x i) : u.level x i = u.step i * x i + u.origin i := rfl
lemma index_apply (j i) : u.index j i = u.step i * j i + u.origin i := rfl
lemma param_apply (z i) : u.param z i = (z i + u.origin i) / u.step i := rfl

lemma step_pos (i) : 0 < (u.step i : ℝ) := by exact_mod_cast u.pos i
lemma step_ne_zero (i) : (u.step i : ℂ) ≠ 0 := by exact_mod_cast (u.pos i).ne'

@[simp] lemma level_zero : u.level 0 = u.origin := by ext; simp [level_apply]
@[simp] lemma index_zero : u.index 0 = u.origin := by ext; simp [index_apply]

@[simp] lemma refl_level (x) : (refl ι).level x = x := by ext; simp [level, refl]
@[simp] lemma refl_param (z) : (refl ι).param z = z := by funext; simp [param, refl]

lemma trans_level (x) : (u.trans v).level x = v.level (u.level x) := by
  ext; simp [trans, level]; ring

lemma trans_param (z) : (u.trans v).param z = u.param (v.param z) := by
  funext i
  have := u.step_ne_zero i
  have := v.step_ne_zero i
  simp [trans, param, level]
  field_simp
  ring

lemma trans_symm : u.trans u.symm = refl ι := by
  ext i <;> have := (u.pos i).ne' <;>
    simp [refl, trans, symm, level] <;> field_simp
  ring

lemma symm_trans : u.symm.trans u = refl ι := by
  ext i <;> have := (u.pos i).ne' <;>
    simp [refl, trans, symm, level] <;> field_simp
  ring

@[simp] lemma symm_level (x) : u.symm.level (u.level x) = x := by
  rw [← trans_level, trans_symm, refl_level]
@[simp] lemma level_symm (x) : u.level (u.symm.level x) = x := by
  rw [← trans_level, symm_trans, refl_level]
@[simp] lemma symm_param (z) : u.symm.param (u.param z) = z := by
  rw [← trans_param, symm_trans, refl_param]
@[simp] lemma param_symm (z) : u.param (u.symm.param z) = z := by
  rw [← trans_param, trans_symm, refl_param]

lemma continuous_level : Continuous u.level := by unfold level; fun_prop
lemma continuous_param : Continuous u.param := by
  refine continuous_pi (fun i => ?_)
  exact ((continuous_apply i).add continuous_const).div_const _

lemma param_re (z i) : (u.param z i).re = ((z i).re + u.origin i) / u.step i := by
  rw [param_apply, ← Complex.ofReal_ratCast (u.step i), Complex.div_ofReal_re]
  simp

lemma param_im (z i) : (u.param z i).im = (z i).im / u.step i := by
  rw [param_apply, ← Complex.ofReal_ratCast (u.step i), Complex.div_ofReal_im]
  simp

lemma param_mem {z} (hz : z ∈ upper) : u.param z ∈ upper := by
  intro i
  rw [param_im]
  exact div_pos (hz i) (u.step_pos i)

lemma param_angle (z x i) :
    angle (u.param z i) (real x i) = angle (z i) (real (u.level x) i) := by
  rw [← angle_scale _ (u.step_pos i) (real x i), param_apply,
    Complex.ofReal_ratCast, mul_div_cancel₀ _ (u.step_ne_zero i)]
  rw [add_comm (z i), ← Complex.ofReal_ratCast (u.origin i), angle_translate]
  simp [real, level_apply]

variable [Fintype ι]

lemma param_right (d z x) :
    right d (u.param z) (real x) = right d z (real (u.level x)) := by
  simp [right, u.param_angle]

lemma param_left (d z x) :
    left d (u.param z) (real x) = left d z (real (u.level x)) := by
  simp [left, u.param_angle]

end Zoom
end OAI.NumberTheory.Langlands.Probe
