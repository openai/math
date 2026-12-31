module

public import OAI.NumberTheory.Langlands.Port.TensorEnd
public import OAI.NumberTheory.Langlands.TensorMeasured
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.ConcreteBasic

/-! # Ports preserve relative rank -/

public section
namespace OAI.NumberTheory.Langlands.Port

open CategoryTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] [Abel C] [Measured C] [TensorMeasured C] {X Y : C}

theorem rk_insert_mk (P : C) (e : IsoA (X ⊗ₒ P) Y) (f : Mor X X) :
    (len C).rk ((mk P e).insert f) = len C P * (len C).rk f := by
  rw [insert_mk, (len C).rk_epic_seq e.inv_epic, (len C).rk_seq_monic _ e.hom_monic]
  exact (tRight_scales P).rk_mul f

theorem rk_insert_mul (p : Port X Y) (f : Mor X X) :
    (len C).rk (p.insert f) * len C X = (len C).rk f * len C Y := by
  cases p with | mk P e =>
  rw [rk_insert_mk, ← (len C).iso e, len_tObj]
  ac_rfl

theorem rk_insert_eq (p : Port X Y) (h : len C X = len C Y) (f : Mor X X) :
    (len C).rk (p.insert f) = (len C).rk f := by
  by_cases hx : len C X = 0
  · apply le_antisymm
    · exact ((len C).rk_le_src _).trans (by rw [← h, hx]; exact (len C).rk_nonneg f)
    · exact ((len C).rk_le_src _).trans (by rw [hx]; exact (len C).rk_nonneg _)
  · apply mul_right_cancel₀ hx
    rw [rk_insert_mul, h]

theorem insert_injective (p : Port X Y) (hy : 0 < len C Y) :
    Function.Injective p.insert := by
  intro f g h
  apply sub_eq_zero.mp
  apply (len_faithful C).rk_eq_zero.mp
  apply mul_right_cancel₀ hy.ne'
  rw [← p.rk_insert_mul, map_sub, h, sub_self, Length.rk_zero, zero_mul, zero_mul]

theorem src_pos (p : Port X Y) (hy : 0 < len C Y) : 0 < len C X := by
  cases p with | mk P e =>
  rw [← (len C).iso e, len_tObj] at hy
  exact pos_of_mul_pos_left hy ((len C).nonneg P)

end OAI.NumberTheory.Langlands.Port
