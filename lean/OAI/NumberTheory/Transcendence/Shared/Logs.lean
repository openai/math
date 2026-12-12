module

public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Complex logarithms of algebraic numbers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence

open Complex

/-- Complex logarithms of (nonzero) algebraic numbers; all branches. -/
def logSpace : Submodule ℚ ℂ where
  carrier := {z | exp z ∈ qbar}
  zero_mem' := show exp 0 ∈ qbar by rw [exp_zero]; exact qbar.one_mem
  add_mem' {x y} hx hy :=
    show exp (x + y) ∈ qbar by rw [exp_add]; exact qbar.mul_mem hx hy
  smul_mem' r z hz := by
    change IsIntegral ℚ (exp (r • z))
    apply IsIntegral.of_pow r.den_pos
    rw [← exp_nat_mul, Rat.smul_def, ← mul_assoc,
      show (r.den : ℂ) * r = (r.num : ℂ) by exact_mod_cast r.den_mul_eq_num]
    rw [exp_int_mul]
    exact zpow_mem (show exp z ∈ qbar from hz) _

@[simp] theorem mem_logSpace (z : ℂ) : z ∈ logSpace ↔ exp z ∈ qbar := Iff.rfl

theorem two_pi_I_mem_logSpace : (2 * Real.pi * I : ℂ) ∈ logSpace := by simp

/-- Field generated over the algebraic numbers by all logarithms of algebraic numbers. -/
def logField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar {z | exp z ∈ qbar}

theorem mem_logField {z : ℂ} (h : exp z ∈ qbar) : z ∈ logField :=
  IntermediateField.subset_adjoin qbar _ h

theorem logField_le {F : IntermediateField qbar ℂ} :
    logField ≤ F ↔ ∀ ⦃z : ℂ⦄, exp z ∈ qbar → z ∈ F :=
  IntermediateField.adjoin_le_iff

end OAI.NumberTheory.Transcendence
