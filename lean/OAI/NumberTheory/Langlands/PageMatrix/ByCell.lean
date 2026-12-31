module

public import OAI.NumberTheory.Langlands.PageMatrix.Box

/-!
# By cells

Formulas for decomposing page matrices into sums by row/column,
and identifying by columns.
-/

public section

namespace OAI.NumberTheory.Langlands.PageMatrix

variable {I J A R : Type*} [Fintype J] [DecidableEq J] [Semiring R]

local notation "ι" => inc (R := R)
local notation "π" => prj (R := R)

theorem prj_cell_mul (j : J) (x : Matrix J A R) (u a) :
    (π (cell j) * x) u a = x j a := by rw [prj_mul]; rfl

theorem mul_inc_cell (x : Matrix A J R) (j : J) (a u) :
    (x * ι (cell j)) a u = x a j := by rw [mul_inc]; rfl

theorem rows {x y : Matrix J A R}
    (h : ∀ j, π (cell j) * x = π (cell j) * y) : x = y := by
  ext j a
  rw [← prj_cell_mul j x () a, h, prj_cell_mul]

theorem columns {x y : Matrix A J R}
    (h : ∀ j, x * ι (cell j) = y * ι (cell j)) : x = y := by
  ext a j
  rw [← mul_inc_cell x j a (), h, mul_inc_cell]

theorem sum_zone_cell : (∑ j : J, zone (R := R) (cell j)) = 1 := by
  ext
  simp [zone_cell, Matrix.sum_apply, Matrix.single, Matrix.one_apply, ite_and]

theorem sum_through (x : Matrix I J R) (y : Matrix J A R) :
    (∑ j, (x * ι (cell j)) * (π (cell j) * y)) = x * y := by
  calc
    _ = x * ((∑ j, zone (R := R) (cell j)) * y) := by
      simp only [zone, Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]
    _ = _ := by rw [sum_zone_cell, Matrix.one_mul]

variable [DecidableEq I]

theorem inc_cell (e : J ↪ I) (j : J) :
    ι e * ι (cell j) = ι (cell (e j)) := inc_mul_inc ..

theorem cell_prj (e : J ↪ I) (j : J) :
    π (cell j) * π e = π (cell (e j)) := prj_mul_prj ..

theorem sum_inc (e : J ↪ I) (x : Matrix J A R) :
    (∑ j, ι (cell (e j)) * (π (cell j) * x)) = ι e * x := by
  simpa only [inc_cell] using sum_through (ι e) x

theorem sum_prj (e : J ↪ I) (x : Matrix A J R) :
    (∑ j, (x * ι (cell j)) * π (cell (e j))) = x * π e := by
  simpa only [cell_prj] using sum_through x (π e)

end OAI.NumberTheory.Langlands.PageMatrix
