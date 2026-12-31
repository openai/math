module

public import OAI.NumberTheory.Langlands.UOpsInd
public import OAI.NumberTheory.Langlands.UnitaryDefs
import OAI.NumberTheory.Langlands.URep.Class.UnitaryBridge
import OAI.NumberTheory.Langlands.Param.IndMore

/-!
# Induction and unitarity
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [SeparatelyContinuousMul H]

@[simp] theorem URep.Class.toParam_ind (x : Class G) (f : G →ₜ* H) :
    (x.ind f).toParam = x.toParam.ind f := by
  by_cases hf : Param.GoodInd f
  · let := hf.finiteIndex
    apply Param.ext
    rw [x.toParam.char_ind_of_char hf x.rep (by simp), ← (x.rep_ind hf).char]
    simp
  · rw [x.ind_of_not_goodInd hf, x.toParam.ind_of_not_goodInd hf, toParam_zero]

namespace Param

theorem Unitary.ind {P : Param G} (h : P.Unitary) (f : G →ₜ* H) : (P.ind f).Unitary := by
  obtain ⟨x, rfl⟩ := P.unitary_iff_exists.mp h
  rw [← URep.Class.toParam_ind]
  exact URep.Class.unitary_toParam _

theorem unitary_ind (P : Param G) {f : G →ₜ* H} (hf : GoodInd f) :
    (P.ind f).Unitary ↔ P.Unitary :=
  ⟨fun h => (h.comp f).of_le (P.le_comp_ind hf), fun h => h.ind f⟩

theorem unitary_comp_of_goodInd (P : Param H) {f : G →ₜ* H} (hf : GoodInd f) :
    (P.comp f).Unitary ↔ P.Unitary :=
  ⟨fun h => (h.ind f).of_le (P.le_ind_comp hf), fun h => h.comp f⟩

end Param
end OAI.NumberTheory.Langlands
