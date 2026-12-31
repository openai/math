module

public import OAI.NumberTheory.Langlands.RamificationIndices
public import OAI.Analysis.Langlands.NormedFieldIsometries

/-!
# Ramification indices in towers
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands

/-- Normed algebra via a tower of norm-preserving extension fields. -/
abbrev compNormedAlgebra (K L M : Type) [NormedField K] [NormedField L] [NormedField M]
    [Algebra K L] [NormSMulClass K L] [Algebra L M] [NormSMulClass L M] :
    NormedAlgebra K M :=
  normedAlgebraOfIsometry
    ((algebraMap L M).comp (algebraMap K L))
    ((isometry_algebraMap L M).comp (isometry_algebraMap _ _))

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

@[simp] lemma ramIndex_self : ramIndex K K = 1 := by
  have h := ord_algebraMap_uniformizer K K
  rw [Algebra.algebraMap_self_apply, ord_uniformizer] at h
  exact Nat.cast_injective (R := WithTop ℤ) (by simpa using h.symm)

@[simp] lemma resDegree_self : resDegree K K = 1 := by
  simpa [resDegree] using Nat.log_pow (one_lt_resCard K) 1

variable {K}

lemma ordInt_inv (x : K) : ordInt x⁻¹ = -ordInt x := by
  simpa using ordInt_zpow x (-1)

lemma ordInt_div {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordInt (x / y) = ordInt x - ordInt y := by
  rw [div_eq_mul_inv, ordInt_mul hx (inv_ne_zero hy), ordInt_inv, sub_eq_add_neg]

lemma ordInt_nonneg {x : K} : 0 ≤ ordInt x ↔ ‖x‖ ≤ 1 := by
  obtain rfl | h := eq_or_ne x 0
  · simp
  rw [← WithTop.coe_nonneg, coe_ordInt h, ord_nonneg]

variable (K)
  (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Algebra K L] [NormSMulClass K L]

lemma ordInt_algebraMap (x : K) :
    ordInt (algebraMap K L x) = ramIndex K L * ordInt x := by
  obtain rfl | h := eq_or_ne x 0
  · simp
  rw [← WithTop.coe_eq_coe, coe_ordInt ((map_ne_zero _).mpr h),
    ord_algebraMap, ← coe_ordInt h, ← WithTop.coe_nsmul, nsmul_eq_mul]

lemma ordInt_smul {x : K} {y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordInt (x • y) = ramIndex K L * ordInt x + ordInt y := by
  rw [Algebra.smul_def, ordInt_mul ((map_ne_zero _).mpr hx) hy, ordInt_algebraMap]

lemma resChar_extension : resChar L = resChar K := by
  rw [resChar_eq_iff, ← map_natCast (algebraMap K L), norm_algebraMap'', ← resChar_eq_iff]

variable (M : Type) [NontriviallyNormedField M] [LocalFld M] [IsUltrametricDist M]
  [Algebra L M] [NormSMulClass L M]

lemma ramIndex_mul : ramIndex K L * ramIndex L M = ramIndex K M := by
  let := compNormedAlgebra K L M
  have he (x : K) : algebraMap K M x = algebraMap L M (algebraMap K L x) := rfl
  have h := ordInt_algebraMap K M (uniformizer K)
  rw [he, ordInt_algebraMap, ordInt_algebraMap, ordInt_uniformizer, mul_one, mul_one,
    mul_comm] at h
  exact_mod_cast h

lemma resDegree_mul : resDegree K L * resDegree L M = resDegree K M := by
  have h : resCard M = resCard K ^ (resDegree K L * resDegree L M) := by
    rw [pow_mul, ← resCard_eq_pow, ← resCard_eq_pow]
  change _ = Nat.log (resCard K) (resCard M)
  rw [h, Nat.log_pow (one_lt_resCard K)]

end OAI.NumberTheory.Langlands
