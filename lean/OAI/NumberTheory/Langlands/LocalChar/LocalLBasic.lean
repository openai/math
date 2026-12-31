module

public import OAI.NumberTheory.Langlands.LocalChar.LocalL
public import OAI.NumberTheory.Langlands.Conjugate
import OAI.NumberTheory.Langlands.LocalFieldModulus
import OAI.NumberTheory.Langlands.LocalEulerFactors

/-!
# Basic properties of the local L-factor
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open Langlands

open Langlands.MerUnits

variable {K : Type} [NontriviallyNormedField K] [LocalFld K]
variable (χ : LocalChar K)

section Finite

variable [IsUltrametricDist K]

theorem normPow_uniformizer (s : ℂ) :
    (normPow K s (uniformizer K) : ℂ) = (resCard K : ℂ) ^ (-s) := by
  have : 0 < resCard K := (one_lt_resCard K).trans' zero_lt_one
  rw [coe_normPow, coe_modulus_uniformizer, Real.log_inv, Complex.ofReal_neg,
    Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr this.ne'), mul_comm _ (-s), neg_mul, mul_neg]
  rw [Complex.ofReal_log (by positivity), Complex.ofReal_natCast]

theorem roots_mul_normPow (s : ℂ) :
    (χ * normPow K s).roots = χ.roots.map ((resCard K : ℂ) ^ (-s) * ·) := by
  rw [roots_mul χ (unramified_normPow s), normPow_uniformizer]

theorem norm_uniformizer :
    ‖(χ (uniformizer K) : ℂ)‖ = (resCard K : ℝ) ^ (-χ.exponent) := by
  rw [norm_apply, coe_modulus_uniformizer, Real.rpow_neg (by positivity), Real.inv_rpow
    (by positivity)]

theorem norm_of_mem_roots {z : ℂ} (hz : z ∈ χ.roots) :
    ‖z‖ = (resCard K : ℝ) ^ (-χ.exponent) := by rw [(mem_roots.mp hz).2, norm_uniformizer]

theorem L_eq_one_of_ramified (hχ : ¬ χ.Unramified) : χ.L = 1 := by
  rw [L_finite, roots_eq_zero hχ, ofRoots_zero]

variable {χ}

theorem Unramified.L_eq (h : χ.Unramified) :
    χ.L = (eulerPoly (resCard K) (χ (uniformizer K)))⁻¹ := by
  rw [L_finite, h.roots_eq, ofRoots_singleton]

theorem Unramified.L_apply (h : χ.Unramified) (s : ℂ) :
    χ.L s = (1 - χ (uniformizer K) * (resCard K : ℂ) ^ (-s))⁻¹ := by
  rw [h.L_eq, inv_apply, eulerPoly_apply (one_lt_resCard K)]

end Finite

theorem L_mul_normPow (s : ℂ) :
    (χ * normPow K s).L = χ.L.translate s := by
  rcases LocalFld.dichotomy K with h|h
  · rw [L_arch, L_arch, shifts_mul_normPow, translate_ofShifts]
    simp only [add_comm _ s]
  · rw [L_finite, L_finite, roots_mul_normPow, translate_ofRoots (one_lt_resCard K)]

theorem L_inv_of_isUnitary (hχ : χ.IsUnitary) : χ⁻¹.L = χ.L.conjugate := by
  rcases LocalFld.dichotomy K with h|h
  · rw [L_arch, L_arch, conjugate_ofShifts, shifts_inv_of_isUnitary _ hχ]
  · rw [L_finite, L_finite, conjugate_ofRoots (one_lt_resCard K), roots_inv_of_isUnitary hχ]

theorem ord_L_right {s : ℂ} (hs : 0 < s.re + χ.exponent) : χ.L.ord s = 0 := by
  rcases LocalFld.dichotomy K with h|h
  · rw [L_arch]
    exact ord_ofShifts_eq_zero fun μ hμ ↦ hs.trans_le
      (by gcongr; exact χ.exponent_le_re_of_mem_shifts hμ)
  · rw [L_finite]
    refine ord_ofRoots_eq_zero (one_lt_resCard K) fun a ha ↦ ?_
    rw [χ.norm_of_mem_roots ha]
    exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast one_lt_resCard K) (by linarith)

theorem L_ne_zero {s : ℂ} (hs : 0 < s.re + χ.exponent) : χ.L s ≠ 0 :=
  (ord_eq_zero_iff _ _).mp (χ.ord_L_right hs)

theorem neg_one_le_ord_L (s : ℂ) : -1 ≤ χ.L.ord s := by
  rcases LocalFld.dichotomy K with h|h
  · rcases absDegree_arch K with d|d
    · rw [χ.L_of_real d, ord_translate, ord_Gammaℝ]; split <;> simp
    · rw [χ.L_of_complex d, ord_translate, ord_Gammaℂ]; split <;> simp
  · by_cases h : χ.Unramified
    · rw [h.L_eq, ord_inv, ord_eulerPoly (one_lt_resCard K)]; split <;> simp
    · rw [χ.L_eq_one_of_ramified h]; simp

private theorem arch_eq_one_of_zero [IsArch K] (he : χ.exponent = 0)
    (h : χ.L.ord 0 ≠ 0) : χ = 1 := by
  have h₁ : ∃ n : ℕ, χ.shift = -n := by
    rcases absDegree_arch K with d|d
    · rw [χ.L_of_real d, ord_translate, zero_add, ord_Gammaℝ] at h
      split at h
      · next he => obtain ⟨n, hn⟩ := he; exact ⟨2*n, by push_cast; exact hn⟩
      · contradiction
    · rw [χ.L_of_complex d, ord_translate, zero_add, ord_Gammaℂ] at h
      split at h
      · assumption
      · contradiction
  obtain ⟨n, hn⟩ := h₁
  have hl := χ.exponent_le_re_shift
  simp only [he, hn, Complex.neg_re, Complex.natCast_re, Right.nonneg_neg_iff] at hl
  have : n = 0 := by exact_mod_cast le_antisymm hl (Nat.cast_nonneg _)
  simp only [this, Nat.cast_zero, neg_zero] at hn
  have hw := χ.re_shift_eq.symm
  have hd : (absDegree K : ℝ) ≠ 0 := by rcases absDegree_arch K with d|d <;> simp [d]
  simp [he, hn, hd] at hw
  simp [shift, hw] at hn
  simpa [hw, hn, arch_zero] using χ.arch_weight_param.symm

theorem ord_L_one_zero : (L (K := K) 1).ord 0 = -1 := by
  rcases LocalFld.dichotomy K with h|h
  · rcases absDegree_arch K with d|d
    · rw [L_of_real _ d, ord_translate, ord_Gammaℝ, ite_eq_left ⟨0, by simp [shift]⟩]
    · rw [L_of_complex _ d, ord_translate, ord_Gammaℂ, ite_eq_left ⟨0, by simp [shift]⟩]
  · rw [unramified_one.L_eq, ord_inv, ord_eulerPoly (one_lt_resCard K)]
    simp

theorem ord_L_neg_zero_iff (h : 0 ≤ χ.exponent) : χ.L.ord 0 < 0 ↔ χ = 1 := by
  constructor
  · intro h0
    have he : χ.exponent = 0 := by
      by_contra hc
      exact h0.ne (χ.ord_L_right (by simpa using h.lt_of_ne (Ne.symm hc)))
    rcases LocalFld.dichotomy K with d|d
    · exact χ.arch_eq_one_of_zero he h0.ne
    · by_cases hu : χ.Unramified
      · rw [hu.L_eq, ord_inv, ord_eulerPoly (one_lt_resCard K), Complex.cpow_zero] at h0
        split at h0
        · exact hu.ext unramified_one (Units.ext ‹_›)
        · simp at h0
      · rw [χ.L_eq_one_of_ramified hu] at h0; simp at h0
  · rintro rfl; simp [ord_L_one_zero]

theorem ord_L_neg_iff {s : ℂ} (h : 0 ≤ s.re + χ.exponent) :
    χ.L.ord s < 0 ↔ χ = normPow K (-s) := by
  have he : 0 ≤ (χ * normPow K s).exponent := by simpa [add_comm χ.exponent]
  simpa [L_mul_normPow, mul_eq_one_iff_eq_inv] using ord_L_neg_zero_iff _ he

end OAI.NumberTheory.Langlands.LocalChar
