module

public import OAI.Probability.Langlands.Amal.Alg.Zip
public import OAI.Probability.Langlands.Amal.Grid.Loom

/-!
# Separating the head color
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open scoped NumberTheory.Langlands.Ac

open Grid

namespace Slots
variable {Λ : Type}

theorem color_cons (r c h) (x : Slots Λ ℕ) :
    color (cons r c h) x = single r (x.row 0) * color c (read tail x) := by
  symm
  refine eq_color _ ?_ ?_
  · rintro (_|n)
    · rw [row_mul,cons_zero,row_single_eq,row_out_color _ _ h,mul_one]
    · rw [row_mul,cons_succ,row_single_ne (fun e => h ⟨_,e⟩),row_color,one_mul]; rfl
  · rw [range_cons]
    intro i hi
    rw [row_mul,row_single_ne (fun e => hi (.inl e)),
      row_out_color _ _ (fun hm => hi (.inr hm)),one_mul]

theorem color_cell (i j) (x : Slots Λ ℕ) :
    color (cell i j) x = single (Grid.row i) (x.row 0) * color (col j) (read tail x) :=
  color_cons ..

def switch : ℕ → ℕ ↪ ℕ
  | 0 => evens
  | _+1 => odds

theorem color_cell_zip (i j) (x : Slots Λ ℕ) :
    color (cell i j) (place switch x) =
      ev (single (Grid.row i) (x.row 0)) * od (color (col j) (read tail x)) := by
  have ho : read tail (place switch x) = od (read tail x) := rfl
  rw [color_cell,row_place,ho,ev,od,place_single,place_color]
  rfl

end Slots

end OAI.Probability.Langlands.Amal
