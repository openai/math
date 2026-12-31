module

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Field.Rat

/-!
# Rational classes modulo integers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- The group ℚ/ℤ (definitionally `AddCircle (1 : ℚ)`; here used without topology). -/
abbrev QZ := ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)

namespace QZ

/-- The quotient map. -/
def ofRat : ℚ →+ QZ := QuotientAddGroup.mk' _

theorem ofRat_surjective : Function.Surjective ofRat :=
  QuotientAddGroup.mk'_surjective _

theorem ofRat_eq_zero (q : ℚ) : ofRat q = 0 ↔ ∃ k : ℤ, (k : ℚ) = q := by
  change (q : QZ) = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  simp only [zsmul_eq_mul, mul_one]

@[simp] theorem ofRat_intCast (k : ℤ) : ofRat (k : ℚ) = 0 := (ofRat_eq_zero _).2 ⟨k, rfl⟩

theorem torsion (x : QZ) : ∃ n : ℕ, n ≠ 0 ∧ n • x = 0 := by
  obtain ⟨q, rfl⟩ := ofRat_surjective x
  exact ⟨q.den, q.den_ne_zero, by rw [← map_nsmul, nsmul_eq_mul, q.den_mul_eq_num, ofRat_intCast]⟩

/-- The class of `1/n`. -/
def frac (n : ℕ) : QZ := ofRat (1 / n)

theorem nsmul_frac_mul (m n : ℕ) (hm : m ≠ 0) :
    m • frac (m * n) = frac n := by
  rw [frac, ← map_nsmul, nsmul_eq_mul, Nat.cast_mul, ← mul_div_assoc,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hm)]
  rfl

@[simp] theorem nsmul_frac (n : ℕ) : n • frac n = 0 := by
  by_cases hn : n = 0
  · rw [hn, zero_smul]
  rw [frac, ← map_nsmul, nsmul_eq_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr hn)]
  exact (ofRat_eq_zero _).2 ⟨1, Int.cast_one⟩

theorem addOrderOf_frac (n : ℕ) (hn : n ≠ 0) : addOrderOf (frac n) = n := by
  refine Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero (nsmul_frac n)) ?_
  let m := addOrderOf (frac n)
  have h : m • frac n = 0 := addOrderOf_dvd_iff_nsmul_eq_zero.1 (dvd_refl _)
  rw [frac, ← map_nsmul, nsmul_eq_mul, mul_one_div, ofRat_eq_zero] at h
  obtain ⟨k, hk⟩ := h
  have hh : (m : ℚ) = (n : ℚ) * k := by
    rw [mul_comm, (eq_div_iff (Nat.cast_ne_zero.mpr hn)).1 hk]
  apply Int.natCast_dvd_natCast.mp
  exact ⟨k, by exact_mod_cast hh⟩

theorem eq_zsmul_frac {n : ℕ} (hn : n ≠ 0) {x : QZ} (hx : n • x = 0) :
    ∃ k : ℤ, x = k • frac n := by
  obtain ⟨q, rfl⟩ := ofRat_surjective x
  rw [← map_nsmul, nsmul_eq_mul, ofRat_eq_zero] at hx
  obtain ⟨k, hk⟩ := hx
  refine ⟨k, ?_⟩
  rw [frac, ← map_zsmul, zsmul_eq_mul, mul_one_div, hk, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]

end QZ
end OAI.NumberTheory.Langlands
