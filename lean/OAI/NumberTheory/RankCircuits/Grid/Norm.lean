module

public import OAI.NumberTheory.RankCircuits.SPD.Metric

/-!
# Some bounds for matrices and vector norms
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Grid
open Matrix

universe u v w


open scoped Matrix.Norms.Frobenius
variable {n m : Type*} [Fintype n] [Fintype m]

def vnorm (x : n → ℝ) := √(x ⬝ᵥ x)

theorem vnorm_nonneg (x : n → ℝ) : 0 ≤ vnorm x := Real.sqrt_nonneg _

theorem vnorm_sq (x : n → ℝ) : vnorm x ^ 2 = x ⬝ᵥ x :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem dot_le (x y : n → ℝ) : x ⬝ᵥ y ≤ vnorm x * vnorm y := by
  simpa [vnorm,dotProduct,sq] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ x y

theorem vnorm_frob (x : n → ℝ) : vnorm x = ‖replicateCol Unit x‖ := by
  apply (sq_eq_sq₀ (vnorm_nonneg _) (norm_nonneg _)).mp
  rw [vnorm_sq,SPD.frob_sq]
  simp [dotProduct,sq]

theorem vnorm_mulVec (A : Matrix m n ℝ) (x : n → ℝ) : vnorm (A *ᵥ x) ≤ ‖A‖ * vnorm x := by
  rw [vnorm_frob,vnorm_frob,replicateCol_mulVec]
  exact frobenius_norm_mul ..

theorem vnorm_neg (x : n → ℝ) : vnorm (-x) = vnorm x := by simp [vnorm]

theorem abs_dot_le (x y : n → ℝ) : |x ⬝ᵥ y| ≤ vnorm x * vnorm y := by
  refine abs_le'.mpr ⟨dot_le .., ?_⟩
  simpa [vnorm_neg] using dot_le (-x) y

theorem vnorm_add (x y : n → ℝ) : vnorm (x+y) ≤ vnorm x + vnorm y := by
  simp only [vnorm_frob]
  exact norm_add_le ..

theorem vnorm_smul (a : ℝ) (x : n → ℝ) : vnorm (a • x) = |a| * vnorm x := by
  simp only [vnorm_frob]
  exact norm_smul a (replicateCol Unit x)

theorem vnorm_euclidean (x : n → ℝ) : vnorm x = ‖WithLp.toLp 2 x‖ := by
  simpa using vnorm_frob x

theorem vnorm_single [DecidableEq n] (i : n) (a : ℝ) : vnorm (Pi.single i a) = |a| := by
  simp [vnorm,← sq, Real.sqrt_sq_eq_abs]

theorem entry_le_vnorm (x : n → ℝ) (i : n) : |x i| ≤ vnorm x := by
  classical
  simpa [vnorm_single] using abs_dot_le x (Pi.single i 1)

theorem row_le_frob (A : Matrix m n ℝ) (i : m) : vnorm (A i) ≤ ‖A‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [vnorm_sq, SPD.frob_sq]
  simp only [dotProduct,← sq]
  exact Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem entry_le_frob (A : Matrix m n ℝ) (i : m) (j : n) : |A i j| ≤ ‖A‖ :=
  (entry_le_vnorm _ _).trans (row_le_frob ..)

theorem vnorm_bound (x : n → ℝ) (b : ℝ) (hb : 0 ≤ b) (h : ∀ i, |x i| ≤ b) :
    vnorm x ≤ √(Fintype.card n)*b := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [vnorm_sq,mul_pow,Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ : n, b^2 := Finset.sum_le_sum fun i _ => by
      rw [← sq]; exact sq_le_sq.mpr ((h i).trans (le_abs_self _))
    _ = _ := by simp

theorem frob_bound (A : Matrix m n ℝ) (b : ℝ) (hb : 0 ≤ b) (h : ∀ i j, |A i j| ≤ b) :
    ‖A‖ ≤ √(Fintype.card m)*√(Fintype.card n)*b := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [SPD.frob_sq,mul_pow,mul_pow,
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ : m, ∑ _ : n, b^2 := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      sq_le_sq.mpr ((h i j).trans (le_abs_self _))
    _ = _ := by simp [mul_assoc]

theorem frob_one [DecidableEq n] : ‖(1 : Matrix n n ℝ)‖ = √(Fintype.card n) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [SPD.frob_sq_trace, Real.sq_sqrt (by positivity)]
  simp

end OAI.NumberTheory.RankCircuits.Grid
