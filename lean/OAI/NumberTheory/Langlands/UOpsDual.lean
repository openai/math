module

public import OAI.NumberTheory.Langlands.UnitaryDualUnit
public import OAI.NumberTheory.Langlands.Comp
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.FRep.FRepClassSimple

/-!
# Duality and twisting on the unitary dual
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  (χ : G →ₜ* ℂ) (hu : ∀ g, ‖χ g‖ = 1)

namespace URep.Class

variable (x : Class G)

@[simp] theorem simple_dual : x.dual.Simple ↔ x.Simple := by
  rw [← simple_toClass, toClass_dual, FRep.Class.simple_dual, simple_toClass]

@[simp] theorem simple_mul_line : (x * line χ hu).Simple ↔ x.Simple := by
  rw [← simple_toClass, toClass_mul, toClass_line, FRep.Class.simple_mul_line, simple_toClass]

end URep.Class

namespace UDual

variable (x : UDual G) (f : H →ₜ* G) (hf : Function.Surjective f)

/-- Contragredient. -/
def dual : UDual G :=
  ⟨x.val.dual, x.val.simple_dual.mpr x.simple⟩

@[simp] theorem val_dual : x.dual.val = x.val.dual := rfl

@[simp] theorem dual_one : (1 : UDual G).dual = 1 := ext URep.Class.dual_one

@[simp] theorem dual_dual : x.dual.dual = x := ext x.val.dual_dual

@[simp] theorem dim_dual : x.dual.dim = x.dim := x.val.dim_dual

@[simp] theorem char_dual (g : G) : x.dual.char g = x.char g⁻¹ :=
  x.val.char_dual g

theorem rep_dual : x.dual.rep.Iso x.rep.dual :=
  x.val.rep_dual

@[simp] theorem comp_one : (1 : UDual G).comp f hf = 1 :=
  ext (URep.Class.comp_one f)

theorem comp_dual : x.dual.comp f hf = (x.comp f hf).dual :=
  ext (x.val.comp_dual f)

/-- Twist by a unitary character. -/
def twist : UDual G :=
  ⟨x.val * URep.Class.line χ hu, (x.val.simple_mul_line χ hu).mpr x.simple⟩

@[simp] theorem val_twist : (x.twist χ hu).val = x.val * URep.Class.line χ hu := rfl

@[simp] theorem dim_twist : (x.twist χ hu).dim = x.dim := by
  change (x.twist χ hu).val.dim = x.val.dim
  simp

@[simp] theorem char_twist (g : G) : (x.twist χ hu).char g = x.char g * χ g := by
  change (x.twist χ hu).val.char g = x.val.char g * _
  simp

theorem rep_twist : (x.twist χ hu).rep.Iso (x.rep.twist χ) := by
  change (x.twist χ hu).val.rep.Iso (x.val.rep.twist χ)
  rw [← FRep.cl_eq_iff, FRep.cl_twist, URep.Class.rep_cl, URep.Class.rep_cl]
  rfl

end UDual
end OAI.NumberTheory.Langlands
