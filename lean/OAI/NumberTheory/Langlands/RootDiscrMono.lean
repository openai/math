module

public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different

/-!
# Monotonicity of root discriminants
-/

public section

namespace OAI.NumberTheory.Langlands

open NumberField Module

variable (K : Type*) [Field K] [NumberField K]

lemma rootDiscr_eq : rootDiscr K =
    ((discr K).natAbs : ℝ) ^ (finrank ℚ K : ℝ)⁻¹ := by
  rw [rootDiscr_def]
  simp

lemma rootDiscr_pow :
    rootDiscr K ^ finrank ℚ K = (discr K).natAbs := by
  rw [rootDiscr_eq]
  exact Real.rpow_inv_natCast_pow (by positivity) Module.finrank_pos.ne'

lemma natAbs_discr_pos : 0 < (discr K).natAbs :=
  Int.natAbs_pos.mpr (discr_ne_zero K)

lemma one_le_rootDiscr : 1 ≤ rootDiscr K := by
  rw [rootDiscr_eq]
  refine Real.one_le_rpow ?_ (by positivity)
  exact_mod_cast Nat.succ_le_of_lt (natAbs_discr_pos K)

lemma rootDiscr_pos : 0 < rootDiscr K := zero_lt_one.trans_le (one_le_rootDiscr K)

lemma rootDiscr_mono {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K →+* L) : rootDiscr K ≤ rootDiscr L := by
  let := f.toAlgebra
  refine le_of_pow_le_pow_left₀ (n := finrank ℚ L)
    Module.finrank_pos.ne' (rootDiscr_pos L).le ?_
  rw [rootDiscr_pow, ← finrank_mul_finrank ℚ K L, pow_mul, rootDiscr_pow]
  norm_cast
  refine Nat.le_of_dvd (natAbs_discr_pos L) ?_
  rw [natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)]
  exact dvd_mul_left _ _

end OAI.NumberTheory.Langlands
