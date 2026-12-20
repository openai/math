module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.RankCircuits.Glaze.Guard

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze


open Real Classical

variable {I J : Type*} {A B : Matrix I I ℝ} {u v : ℝ}

def pushZ (M : Matrix I J ℤ) : Matrix I J ℝ := M.map (Int.castRingHom ℝ)

def trim (d : ℕ) (A : Matrix I I ℝ) : Matrix I I ℤ :=
  A.map (fun x => round (d*x))

lemma trim_int (d : ℕ) (M : Matrix I I ℤ) : trim d (pushZ M) = d • M := by
  ext i j
  rw [Matrix.smul_apply,nsmul_eq_mul]
  change round ((d:ℝ) * (M i j : ℝ)) = _
  rw [← Int.cast_natCast (R := ℝ), ←Int.cast_mul,round_intCast]

lemma trim_zero {d : ℕ} (h : ∀ i j, d * ‖A i j‖ < 1 / (2 : ℝ)) : trim d A = 0 := by
  ext i j
  rw [Matrix.zero_apply]
  apply round_eq_iff.mpr
  have g : |(d:ℝ) * A i j| < 1 / 2 := by
    rw [abs_mul, Nat.abs_cast]; exact h i j
  constructor <;> push_cast <;> linarith [abs_lt.mp g]

namespace Guard
variable [Finite I]

lemma err (h : Guard u A) (d : ℕ) : Guard u (d • A - pushZ (trim d A)) := by
  cases nonempty_fintype I
  apply iff.mpr; intro i
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) (iff.mp h i)
  simp only [pushZ,trim,Matrix.sub_apply,Matrix.smul_apply,Matrix.map_apply,
    Int.coe_castRingHom]
  rw [nsmul_eq_mul]
  by_cases hz : A i j = 0
  · simp [hz]
  refine le_trans ?_ (weight_ne hz)
  rw [weight]
  split
  · exact zero_le_one
  exact max_le le_rfl ((abs_sub_round _).trans (by norm_num))

variable {d : ℕ}

lemma scaled (h : Guard u A) (p : 1 ≤ (d : ℝ)) : Guard (log d + u) (d • A) := by
  cases nonempty_fintype I
  rw [← one_mul A, ←Matrix.smul_mul]
  refine mul ?_ h
  rw [← Matrix.diagonal_one, ←Matrix.diagonal_smul]
  exact diagonal _ (log_nonneg p) (by simp [exp_log (by linarith : 0 < (d:ℝ))])

lemma snap (h : Guard u A) (p : 1 ≤ (d : ℝ)) :
    Guard (log d + u + 1) (pushZ (trim d A)) := by
  simpa [max_eq_left (by linarith [log_nonneg p] : u ≤ log d + u)] using
    (h.scaled p).sub (h.err d)

lemma err_add (h : Guard u A) (g : Guard v B) (d : ℕ) :
    Guard (max u v + 1 + 1) (pushZ (trim d (A+B) - trim d A - trim d B)) := by
  have a := ((h.err d).add (g.err d)).sub ((h.add g).err d)
  rw [smul_add, max_self] at a
  convert a using 1
  ext; simp only [pushZ,Matrix.map_apply,Matrix.add_apply,Matrix.sub_apply,map_sub]; abel

end Guard

lemma Guard.err_mul [Fintype I] (h : Guard u A) (g : Guard v B) {d : ℕ} (p : 1 ≤ (d : ℝ)) :
    Guard (log d + u + v + 3) (pushZ (trim d A * trim d B - d • trim d (A*B))) := by
  have k₁ := (h.err d).mul (g.snap p)
  have k₂ := (h.scaled p).mul (g.err d)
  have k₃ := ((h.mul g).err d).scaled p
  have k := k₃.sub (k₁.add k₂)
  convert k.mono (show _ ≤ log d + u + v + 3 by
    rw [← le_sub_iff_add_le]
    exact max_le (by linarith) (le_sub_iff_add_le.mp (max_le (by linarith) (by linarith)))) using 1
  change (Int.castRingHom ℝ).mapMatrix _ = _
  rw [map_sub,map_mul,map_nsmul,smul_sub, sub_mul, mul_sub, Matrix.smul_mul _ A (d • _),
    Matrix.mul_smul]
  simp only [pushZ,RingHom.mapMatrix_apply]
  abel

lemma pushZ_mulVec [Fintype J] (M : Matrix I J ℤ) (x : J → ℤ) :
    (pushZ M).mulVec (fun j => (x j : ℝ)) = fun i => (M.mulVec x i : ℝ) := by
  ext; simp [pushZ,Matrix.mulVec,dotProduct]

lemma Guard.box [Fintype J] {M : Matrix I J ℤ} (h : Guard u (pushZ M))
    (x : J → ℤ) (b : ∀ j, |(x j : ℝ)| ≤ exp v) (i : I) :
    |(M.mulVec x i : ℝ)| ≤ exp (v + u) := by
  rw [← congrFun (pushZ_mulVec ..) i,exp_add, mul_comm]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.row i) (exp_pos _).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (b j) (abs_nonneg _)

end OAI.NumberTheory.RankCircuits.Glaze
