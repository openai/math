module

public import OAI.NumberTheory.ShaAV.Line.Shift
public import OAI.NumberTheory.ShaAV.Line.ShiftAlgebra

/-!
# Recurrence for the translation scalar: isometry
-/

public section
noncomputable section

open OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

namespace SAV.AV

open ShiftAlgebra

variable (X : AV) [X.Standard]

lemma shift_ne_zero (m : ℕ) (x y : X) : X.shift m x y ≠ 0 := by
  induction m using Nat.twoStepInduction with
  | zero => rw [shift]; exact one_ne_zero
  | one => rw [shift]; exact X.para_ne_zero _ _
  | more m h h' =>
    rw [shift]
    exact mul_ne_zero (div_ne_zero (pow_ne_zero _ h') h) (X.para_ne_zero _ _)

lemma Stable.shift_act {X : AV} [X.Standard] {g : AutC}
    (hg : X.Stable g) (m : ℕ) (x y : X) :
    X.shift m (X.act g x) (X.act g y) = g (X.shift m x y) := by
  induction m using Nat.twoStepInduction with
  | zero => rw [shift, shift, map_one]
  | one => rw [shift, shift, hg.para_act]
  | more m h h' =>
    conv_rhs => rw [shift]
    rw [shift, h', h, ←hg.act_nsmul, ←hg.act_sub, hg.para_act, map_mul, map_div₀, map_pow]

variable [X.Algebraic] [MetricKit] (w : World)

/-- Inverse metric weight as a unit; scalar norms for trivializing sections
then have exactly the same formulas as the associated line bundles. -/
def inverseWeight (x : X) : ℝˣ :=
  (Units.mk0 (X.weight w x) (X.weight_pos w x).ne')⁻¹

lemma inverseWeight_val (x : X) :
    (X.inverseWeight w x : ℝ) = (X.weight w x)⁻¹ := by simp [inverseWeight]

lemma normer_norm (m : ℕ) (x : X) :
    w.v (X.normer m x) =
      ↑(X.inverseWeight w x ^ (m^2) / X.inverseWeight w (m • x)) := by
  simp only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, inverseWeight_val]
  rw [inv_pow]
  mist only [X.weight_normer_nat w m x]

lemma para_norm (x y : X) :
    w.v (X.para x y) =
      ↑(X.inverseWeight w x ^ 2 * X.inverseWeight w y ^ 2 /
        (X.inverseWeight w (x+y) * X.inverseWeight w (x-y))) := by
  simp only [Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val, inverseWeight_val]
  mist only [X.weight_para w x y]

lemma shift_norm (m : ℕ) (x y : X) :
    w.v (X.shift m x y) =
      ↑(ratio m (X.inverseWeight w x) (X.inverseWeight w y)
        (X.inverseWeight w (x+y)) (X.inverseWeight w (x - m • y))) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [shift]
  | one => rw [shift, one_smul, ratio_one, para_norm]
  | more m h h' =>
    have he : x - (m+1) • y + y = x - m • y := by rw [succ_nsmul]; abel
    have hd : x - (m+1) • y - y = x - (m+2) • y := by rw [sub_sub, ←succ_nsmul]
    rw [shift, map_mul, map_div₀, map_pow, h, h', para_norm, he, hd,
      ratio_step m _ _ _ (X.inverseWeight w (x - m • y)) (X.inverseWeight w (x - (m+1) • y))]
    simp only [Units.val_mul, Units.val_div_eq_div_val, Units.val_pow_eq_pow_val]

lemma weight_shift (m : ℕ) (x y : X) :
    w.v (X.shift m x y) * X.weight w x ^ (m+1) * X.weight w y ^ (m*(m+1)) =
      X.weight w (x+y) ^ m * X.weight w (x - m • y) := by
  rw [shift_norm]
  simp only [ratio, Units.val_div_eq_div_val, Units.val_mul, Units.val_pow_eq_pow_val,
    inverseWeight_val, inv_pow]
  mist only

end SAV.AV
