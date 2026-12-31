module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Basic
public import OAI.ArithmeticGeometry.Langlands.Word.RedLin

/-!
# Row congruence

Agreement of rows through any precision is itself a group congruence, by integral left and
right translation. It determines column, coefficient and action through that precision too.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rows

open ArithmeticGeometry.Langlands.Word Module

variable {G K : Type} [Group G] [TopologicalSpace G]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  (R : Rows G K) {n : ℕ}

theorem row_red (g : G) : RedVec (R.row g) (redVec n (R.row g)) :=
  redVec_self (R.norm_row_le g)

theorem col_red (g : G) : RedVec (R.col g) (redVec n (R.col g)) :=
  redVec_self (R.norm_col_le g)

theorem dot_red (g h : G) :
    redVec n (R.row g) ⬝ᵥ redVec n (R.col h) = red n (R.coeff (g * h⁻¹)) := by
  rw [← R.dot]
  exact ((R.row_red g).dot (R.col_red h)).eq.symm

theorem act_red (g h : G) :
    redLin n (R.act g) (redVec n (R.row h)) = redVec n (R.row (g * h)) := by
  rw [← R.act_row]
  exact ((R.row_red h).map (fun x ↦ (R.norm_act g x).le)).eq.symm

theorem right_red (g h : G) :
    redLin n (R.right h) (redVec n (R.row g)) = redVec n (R.row (g * h)) := by
  rw [← R.right_row]
  exact ((R.row_red g).map (fun x ↦ (R.norm_right h x).le)).eq.symm

/-- Row congruence at precision `n`, i.e., modulo the `n`th power of the residue characteristic. -/
def Congr (n : ℕ) (x y : G) : Prop := redVec n (R.row x) = redVec n (R.row y)

variable {R} {x y z w : G}

theorem congr_iff :
    R.Congr n x y ↔ ‖R.row x - R.row y‖ ≤ (((resChar K).val : ℝ) ^ n)⁻¹ :=
  (R.row_red x).eq_iff (R.row_red y)

namespace Congr

@[refl] theorem refl (x : G) : R.Congr n x x := Eq.refl _

theorem row (h : R.Congr n x y) : redVec n (R.row x) = redVec n (R.row y) := h

@[symm] theorem symm (h : R.Congr n x y) : R.Congr n y x := h.row.symm

theorem trans (h : R.Congr n x y) (h' : R.Congr n y z) : R.Congr n x z := h.row.trans h'.row

theorem mono {m : ℕ} (h : R.Congr n x y) (le : m ≤ n) : R.Congr m x y := by
  unfold Congr
  funext i
  rw [redVec_apply, redVec_apply, ← reduce_red le, ← reduce_red le]
  exact congrArg (reduce le) (congrFun h.row i)

theorem mul_left (h : R.Congr n x y) (z : G) : R.Congr n (z * x) (z * y) := by
  unfold Congr
  rw [← R.act_red, h.row, R.act_red]

theorem mul_right (h : R.Congr n x y) (z : G) : R.Congr n (x * z) (y * z) := by
  unfold Congr
  rw [← R.right_red, h.row, R.right_red]

theorem mul (h : R.Congr n x y) (h' : R.Congr n z w) : R.Congr n (x * z) (y * w) :=
  (h.mul_right z).trans (h'.mul_left y)

theorem inv (h : R.Congr n x y) : R.Congr n x⁻¹ y⁻¹ := by
  simpa using ((h.symm.mul_right y⁻¹).mul_left x⁻¹)

theorem act (h : R.Congr n x y) : redLin n (R.act x) = redLin n (R.act y) := by
  apply (Pi.basisFun _ _).ext
  intro i
  rw [redLin_basisFun, redLin_basisFun, R.act_basisFun, R.act_basisFun]
  exact h.mul_right _

theorem coeff (h : R.Congr n x y) : red n (R.coeff x) = red n (R.coeff y) := by
  have hx := R.dot_red (n := n) x 1
  rw [h.row, R.dot_red, inv_one, mul_one, mul_one] at hx
  exact hx.symm

theorem col (h : R.Congr n x y) : redVec n (R.col x) = redVec n (R.col y) := by
  funext i
  rw [redVec_apply, redVec_apply, R.col_apply, R.col_apply]
  exact (h.inv.mul_left _).coeff

end Congr

theorem congr_of_act (h : redLin n (R.act x) = redLin n (R.act y)) : R.Congr n x y := by
  have hx := R.act_red (n := n) x 1
  rw [h, R.act_red, mul_one, mul_one] at hx
  exact hx.symm

end OAI.NumberTheory.Langlands.WeightMonodromy.Rows
