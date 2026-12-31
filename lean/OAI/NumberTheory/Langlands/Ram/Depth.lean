module

public import OAI.NumberTheory.Langlands.RamificationIndices
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Real valuation in relative units

`depth K x` is normalized to give uniformizers of K depth one. Only
the norm of x matters; we can take x in another normed field without
a given K-algebra structure.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Ram

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {M N : Type} [NormedField M] [NormedField N]

/-- Logarithmic valuation in K units. -/
def depth (x : M) : WithTop ℝ :=
  open Classical in
  if x = 0 then ⊤ else (Real.log ‖x‖ / Real.log ‖(uniformizer K : K)‖ : ℝ)

@[simp] theorem depth_zero : depth K (0 : M) = ⊤ := by simp [depth]

theorem depth_of_ne_zero {x : M} (hx : x ≠ 0) :
    depth K x = (Real.log ‖x‖ / Real.log ‖(uniformizer K : K)‖ : ℝ) :=
  ite_eq_right hx

@[simp] theorem depth_eq_top {x : M} : depth K x = ⊤ ↔ x = 0 := by
  by_cases hx : x = 0 <;> simp [depth, hx]

@[simp] theorem depth_one : depth K (1 : M) = 0 := by simp [depth]

theorem depth_mul (x y : M) : depth K (x * y) = depth K x + depth K y := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  obtain rfl | hy := eq_or_ne y 0
  · simp
  rw [depth_of_ne_zero K (mul_ne_zero hx hy), depth_of_ne_zero K hx, depth_of_ne_zero K hy,
    norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy),
    add_div, WithTop.coe_add]

theorem depth_pow (x : M) (n : ℕ) : depth K (x ^ n) = n • depth K x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, depth_mul, ih, succ_nsmul]

private lemma log_neg : Real.log ‖(uniformizer K : K)‖ < 0 :=
  Real.log_neg (norm_pos_iff.mpr (uniformizer K).ne_zero) (norm_uniformizer_lt_one K)

theorem depth_le_depth {x : M} {y : N} : depth K x ≤ depth K y ↔ ‖y‖ ≤ ‖x‖ := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  obtain rfl | hy := eq_or_ne y 0
  · simp
  rw [depth_of_ne_zero K hx, depth_of_ne_zero K hy, WithTop.coe_le_coe,
    div_le_div_right_of_neg (log_neg K),
    Real.log_le_log_iff (norm_pos_iff.mpr hy) (norm_pos_iff.mpr hx)]

theorem depth_lt_depth {x : M} {y : N} : depth K x < depth K y ↔ ‖y‖ < ‖x‖ := by
  rw [← not_le, depth_le_depth, not_le]

theorem depth_eq_depth {x : M} {y : N} : depth K x = depth K y ↔ ‖x‖ = ‖y‖ := by
  rw [le_antisymm_iff, depth_le_depth, depth_le_depth, and_comm, ← le_antisymm_iff]

@[simp] theorem depth_neg (x : M) : depth K (-x) = depth K x := by
  rw [depth_eq_depth, norm_neg]

theorem depth_sub_symm (x y : M) : depth K (x - y) = depth K (y - x) := by
  rw [depth_eq_depth, norm_sub_rev]

theorem depth_nonneg {x : M} : 0 ≤ depth K x ↔ ‖x‖ ≤ 1 := by
  rw [← depth_one K (M := M), depth_le_depth, norm_one]

theorem depth_pos {x : M} : 0 < depth K x ↔ ‖x‖ < 1 := by
  rw [← depth_one K (M := M), depth_lt_depth, norm_one]

theorem depth_eq_zero {x : M} : depth K x = 0 ↔ ‖x‖ = 1 := by
  rw [← depth_one K (M := M), depth_eq_depth, norm_one]

theorem depth_algebraMap (N : Type) [NormedField N] [Algebra M N] [NormSMulClass M N]
    (x : M) : depth K (algebraMap M N x) = depth K x := by
  rw [depth_eq_depth, norm_algebraMap'']

theorem min_le_depth_add [IsUltrametricDist M] (x y : M) :
    min (depth K x) (depth K y) ≤ depth K (x + y) := by
  rw [min_le_iff, depth_le_depth, depth_le_depth, ← le_max_iff]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem min_le_depth_sub [IsUltrametricDist M] (x y : M) :
    min (depth K x) (depth K y) ≤ depth K (x - y) := by
  simpa only [depth_neg, sub_eq_add_neg] using min_le_depth_add K x (-y)

theorem min_le_depth_sub_trans [IsUltrametricDist M] (x y z : M) :
    min (depth K (x - y)) (depth K (y - z)) ≤ depth K (x - z) := by
  simpa using min_le_depth_add K (x - y) (y - z)

@[simp] theorem depth_uniformizer : depth K (uniformizer K : K) = 1 := by
  rw [depth_of_ne_zero K (uniformizer K).ne_zero, div_self (log_neg K).ne]
  rfl

variable {K} in
theorem depth_eq_ordInt {x : K} (hx : x ≠ 0) :
    depth K x = (ordInt x : ℝ) := by
  rw [depth_of_ne_zero K hx, (isUnif_uniformizer K).norm_eq_zpow hx, Real.log_zpow,
    mul_div_cancel_right₀ _ (log_neg K).ne]

variable (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    [Algebra K L] [NormSMulClass K L]

theorem depth_extension (x : M) : depth L x = ramIndex K L • depth K x := by
  have h : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  obtain rfl | hx := eq_or_ne x 0
  · obtain ⟨n, e⟩ := Nat.exists_eq_succ_of_ne_zero (ramIndex_pos K L).ne'
    rw [depth_zero, depth_zero, e, succ_nsmul, WithTop.add_top]
  rw [depth_of_ne_zero K hx, depth_of_ne_zero L hx, ← WithTop.coe_nsmul, nsmul_eq_mul,
    norm_uniformizer_eq K L, Real.log_pow, mul_comm (ramIndex K L : ℝ) (Real.log _),
    div_mul_eq_div_div, mul_div_cancel₀ _ h.ne']


theorem depth_eq_div_ramIndex {x : L} (hx : x ≠ 0) :
    depth K x = (ordInt x / (ramIndex K L : ℝ) : ℝ) := by
  have e := depth_extension K L x
  rw [depth_eq_ordInt hx, depth_of_ne_zero K hx, ← WithTop.coe_nsmul, nsmul_eq_mul,
    WithTop.coe_eq_coe] at e
  have h : (ramIndex K L : ℝ) ≠ 0 := by exact_mod_cast (ramIndex_pos K L).ne'
  rw [e, mul_div_cancel_left₀ _ h, depth_of_ne_zero K hx]

theorem inv_ramIndex_le_depth {x : L} :
    ((1 / (ramIndex K L : ℝ) : ℝ) : WithTop ℝ) ≤ depth K x ↔ ‖x‖ < 1 := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  have h : (0 : ℝ) < ramIndex K L := by exact_mod_cast ramIndex_pos K L
  rw [depth_eq_div_ramIndex K L hx, WithTop.coe_le_coe, div_le_div_iff_of_pos_right h,
    ← ord_pos, ← coe_ordInt hx, WithTop.coe_pos]
  exact_mod_cast Int.add_one_le_iff (a := 0)

end OAI.NumberTheory.Langlands.Ram
