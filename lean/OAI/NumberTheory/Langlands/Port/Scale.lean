module

public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.Port.Rect
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Scaling of length under ports (also at zero objects) -/

public section
namespace OAI.NumberTheory.Langlands.Port

open CategoryTheory.Langlands

open scoped Ac
variable {A : Ac} [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
  {X Y : A} (p : Port X Y)
local notation "ν" => Length.sb (len A)

theorem len_multiple (p : Port X Y) : ∃ d, len A Y = d * len A X := by
  cases p with | mk P e =>
  exact ⟨len A P, by rw [← (len A).iso e, len_tObj, mul_comm]⟩

theorem sb_place {d} (e : len A Y = d * len A X) (U : Sb X) :
    ν (p.sub U) = d * ν U := by
  cases p with | mk P i =>
  rw [sub_mk, (len A).sb_push_monic i.hom_monic, (tRight_scales _).sb_mul]
  rw [← (len A).iso i, len_tObj, mul_comm] at e
  by_cases h : len A X = 0
  · rw [show ν U = 0 from le_antisymm (((len A).sb_le U).trans_eq h) ((len A).sb_nonneg U)]
    simp
  · rw [mul_right_cancel₀ h e]

theorem sb_array {I : Type*} [Finite I] {d} (e : len A Y = d * len A X)
    (U : Sb (copies I X)) : ν ((p.array I).sub U) = d * ν U := by
  apply sb_place
  let := Fintype.ofFinite I
  simp only [copies, Length.apply_bipro, e, Finset.mul_sum]

end OAI.NumberTheory.Langlands.Port
