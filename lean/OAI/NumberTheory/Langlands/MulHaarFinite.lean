module

public import OAI.NumberTheory.Langlands.LocalFieldPolarCoordinates
public import OAI.NumberTheory.Langlands.Uniformizer
import OAI.NumberTheory.Langlands.LocalFieldModulus

/-!
# Finite-place time formulas and multiplicative Haar measure
-/

public section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory Real Set

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

theorem localTime_na (x : Kˣ) :
    (localTime K x).toAdd = ordInt x.val * log (resCard K) := by
  rw [localTime_apply, coe_modulus_eq_zpow x.ne_zero, log_zpow, Int.cast_neg, neg_mul, neg_neg]

theorem half_lt_log_resCard : 1 / 2 < log (resCard K) := by
  have h : log (2 : ℝ)⁻¹ < (2 : ℝ)⁻¹ - 1 :=
    log_lt_sub_one_of_pos (by norm_num) (by norm_num)
  rw [Real.log_inv] at h
  have h2 : 2 ≤ resCard K := one_lt_resCard K
  exact lt_of_lt_of_le (by linarith : 1 / 2 < log 2)
    (log_le_log (by norm_num) (by exact_mod_cast h2))

theorem mem_localUnit_na (x : Kˣ) :
    x ∈ localUnit K ↔ ordInt x.val = 0 := by
  have h : 0 < log (resCard K) := by linarith [half_lt_log_resCard K]
  rw [mem_localUnit_time, ← Multiplicative.toAdd.injective.eq_iff, toAdd_one, localTime_na,
    mul_eq_zero, or_iff_left h.ne', Int.cast_eq_zero]

theorem localTime_na_slab :
    (fun x => (localTime K x).toAdd) ⁻¹' Icc (-1 / 2) (1 / 2) = (localUnit K : Set Kˣ) := by
  ext x
  simp only [mem_preimage, mem_Icc, localTime_na]
  change _ ↔ x ∈ localUnit K
  rw [mem_localUnit_na]
  have h := half_lt_log_resCard K
  constructor
  · rintro ⟨hl, hr⟩
    rcases lt_trichotomy (ordInt x.val) 0 with hx | hx | hx
    · have hi : ordInt x.val ≤ -1 := by omega
      have hr : (ordInt x.val : ℝ) ≤ -1 := by exact_mod_cast hi
      nlinarith
    · exact hx
    · have hi : 1 ≤ ordInt x.val := by omega
      have hl : (1 : ℝ) ≤ ordInt x.val := by exact_mod_cast hi
      nlinarith
  · intro hx; rw [hx]; norm_num

variable [MeasurableSpace K] [BorelSpace K]

theorem mulHaar_localUnit : mulHaar K (localUnit K) = 1 :=
  localTime_na_slab K ▸ mulHaar_slab K

theorem eq_mulHaar_na (μ : Measure Kˣ) [μ.IsMulLeftInvariant]
    (h : μ (localUnit K) = 1) : μ = mulHaar K :=
  eq_mulHaar K μ (by rwa [localTime_na_slab])

theorem mulHaar_shell (n : ℤ) : mulHaar K {x : Kˣ | ordInt x.val = n} = 1 := by
  obtain ⟨y, hy⟩ := ordHom_surjective K (.ofAdd n)
  have hy : ordInt y.val = n := congrArg Multiplicative.toAdd hy
  rw [← measure_preimage_mul _ y, ← mulHaar_localUnit K]
  congr 1
  ext x
  change ordInt (y.val * x.val) = n ↔ x ∈ localUnit K
  rw [ordInt_mul y.ne_zero x.ne_zero, hy, add_eq_left, mem_localUnit_na]

theorem ordInt_preserving :
    MeasurePreserving (fun x : Kˣ => ordInt x.val) (mulHaar K) Measure.count := by
  have hc : Continuous (fun x : Kˣ => ordInt x.val) :=
    (ordHom K).continuous
  refine ⟨hc.measurable, Measure.ext_of_singleton ?_⟩
  intro n
  rw [Measure.map_apply hc.measurable (measurableSet_singleton _), Measure.count_singleton]
  exact mulHaar_shell K n

end OAI.NumberTheory.Langlands
