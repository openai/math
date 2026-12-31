module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Permission.Basic

/-!
# Reference substitution
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Permission

open CategoryTheory FundamentalCurve Context

variable {Z : Type} [TopologicalSpace Z] [Group Z] {U : Set Z} (hU : IsOpen U)
variable {f : Z} (hf : f ∉ U)
local notation "P" => pair U hU

@[expose] public section

/-- Probe at relative pose f. -/
def peg (hf : f ∉ U) : single Z ⟶ P :=
  ⟨toFree fun i => ⟨(0 : Fin 1), if i = 0 then f else 1⟩, by
    rw [respect_iff]
    intro p x hx
    obtain rfl : p = PairIdx.two := @Subsingleton.elim (PairIdx 2) _ _ _
    rw [allowed_eq (by rfl)]
    change f ≠ x * 1
    rw [mul_one]
    exact ne_of_mem_of_not_mem hx hf |>.symm⟩

lemma peg_0 : (peg hU hf).sub.label (0 : Fin 2) = ⟨(0 : Fin 1), f⟩ := rfl
lemma peg_1 : (peg hU hf).sub.label (1 : Fin 2) = ⟨(0 : Fin 1), 1⟩ := rfl

/-- Move leg one to relative pose f against leg two. -/
def snap (hf : f ∉ U) : P ⟶ P :=
  ofLabel ((P).ctx.coord (1 : Fin 2)) ≫ peg hU hf

lemma snap_0 : (snap hU hf).sub.label (0 : Fin 2) = ⟨(1 : Fin 2), f⟩ :=
  Label.ext rfl (mul_one f)
lemma snap_1 : (snap hU hf).sub.label (1 : Fin 2) = ⟨(1 : Fin 2), 1⟩ :=
  Label.ext rfl (mul_one 1)
end

end OAI.NumberTheory.Langlands.HeckeLFunctions.Permission
