module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Basic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Shifts.RowsShifts

/-!
# Cyclic rows

Successive left shifts through the degree of the minimal polynomial are linearly independent.
All choices of base point differ via an isometric right translation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rows

open Module Polynomial

variable {G K : Type} [Group G] [TopologicalSpace G] [NormedField K] (R : Rows G K)

def shifts (g : G) : Shifts G K R.ι where
  row := R.row
  span_row := R.span_row
  g := g
  act := R.act g
  act_row _ := R.act_row ..
  right := R.right
  right_row _ _ := R.right_row ..

theorem linearIndependent_shift (g h : G) :
    LinearIndependent K (fun i : Fin (minpoly K (R.act g)).natDegree ↦
      R.row (g ^ (i : ℕ) * h)) :=
  (R.shifts g).linearIndependent_shift h

theorem row_shift_sum (g h : G) (k : ℕ) :
    R.row (g ^ k * h) =
      ∑ i : Fin (minpoly K (R.act g)).natDegree,
        (X ^ k %ₘ minpoly K (R.act g)).coeff i • R.row (g ^ (i : ℕ) * h) :=
  (R.shifts g).row_shift_sum h k

/-- Uniformly bounded duals to the cyclic rows; transport by right translation. -/
theorem bounded_dual_shift [IsUltrametricDist K] (g : G) :
    ∃ C : ℝ, ∀ (h : G) (i : Fin (minpoly K (R.act g)).natDegree),
      ∃ v : R.ι → K, ‖v‖ ≤ C ∧
        ∀ j : Fin (minpoly K (R.act g)).natDegree,
          R.row (g ^ (j : ℕ) * h) ⬝ᵥ v = if j = i then 1 else 0 :=
  (R.shifts g).bounded_dual_shift (fun _ _ ↦ (R.norm_right ..).le)

end OAI.NumberTheory.Langlands.WeightMonodromy.Rows
