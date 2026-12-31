module

public import OAI.Analysis.Langlands.Age.Tuned
public import OAI.NumberTheory.Langlands.Reel.Film
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Basic consequences of tint validity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Reel.Tint

open scoped Matrix

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {D : Hub} {n d : ℕ} {τ : C.Tint D n}

namespace Arch

variable (h : τ.Arch)
include h

theorem T_mul' (a : C.base.G) {b} (hb : C.paint b = 1) :
    τ.T (a * b) = τ.T a * τ.T b := by
  by_cases ha : C.paint a = 1
  · exact h.T_mul ha _
  have : C.paint (a * b) ≠ 1 := by simpa [hb]
  rw [h.T_zero this, h.T_zero ha, zero_mul]

theorem unitary {a : C.base.G} (ha : C.paint a = 1) :
    τ.T a ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  constructor
  · change (τ.T a)ᴴ * τ.T a = 1
    rw [← h.T_inv, ← h.T_mul' _ ha, inv_mul_cancel, h.T_one]
  · change τ.T a * (τ.T a)ᴴ = 1
    rw [← h.T_inv, ← h.T_mul ha, mul_inv_cancel, h.T_one]

theorem norm_entry (a i j) : ‖τ.T a i j‖ ≤ 1 := by
  by_cases ha : C.paint a = 1
  · exact entry_norm_bound_of_unitary (h.unitary ha) _ _
  simp [h.T_zero ha]

theorem continuous_U : Continuous τ.U := by
  unfold U rep
  have := h.continuous
  fun_prop

theorem U_mul {a : TimeGroup C.base.G} (ha : C.paint a.2 = 1) (b) :
    τ.U (a*b) = τ.U b * τ.U a := by
  have ha' : C.paint a.2⁻¹ = 1 := by simp [ha]
  simp [U, rep, h.T_mul' _ ha', mul_add, add_div, Real.exp_add, mul_smul]
  exact smul_comm _ _ _

theorem U_mul' (a : TimeGroup C.base.G) {b : TimeGroup C.base.G} (hb : C.paint b.2 = 1) :
    τ.U (a*b) = τ.U b * τ.U a := by
  have hb' : C.paint b.2⁻¹ = 1 := by simp [hb]
  simp [U, rep, h.T_mul hb', mul_add, add_div, Real.exp_add, mul_smul]
  exact smul_comm _ _ _

theorem U_one : τ.U 1 = 1 := by simp [U, rep, h.T_one]

end Arch

namespace Valid

variable (h : τ.Valid d)
include h

theorem V_mul' (k : ℕ) (a : C.A k) {b} (hb : C.dye k b = 1) :
    τ.V k (a * b) = τ.V k a * τ.V k b := by
  by_cases ha : C.dye k a = 1
  · exact h.V_mul k ha _
  have : C.dye k (a * b) ≠ 1 := by simpa [hb]
  rw [h.V_zero k this, h.V_zero k ha, zero_mul]

end Valid


namespace Arch

open Analysis.Langlands
open Filter
open scoped Topology
variable (h : τ.Arch)
include h

theorem tuned (i j) : Age.Tuned (fun x => τ.T x i j) := by
  refine Age.Tuned.of_complex_shifts (h.continuous.matrix_elem i j)
    (fun x k => τ.T x i k) (fun k y => τ.T y k j) ?_
  have : ∀ᶠ a in 𝓝 (C.paint 1), a = 1 := by simp [nhds_discrete]
  filter_upwards [(C.paint.continuous.tendsto 1).eventually this] with x hx y
  rw [h.T_mul hx, Matrix.mul_apply]

theorem tuned_inv (i j) : Age.Tuned (fun x => τ.T x⁻¹ i j) := by
  simpa [h.T_inv] using (h.tuned j i).conj

end Arch
end OAI.NumberTheory.Langlands.Reel.Tint
