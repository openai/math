module

public import OAI.NumberTheory.Langlands.Parabolic
public import OAI.NumberTheory.Langlands.MGL.Ratios
public import OAI.NumberTheory.Langlands.MGL.LocalDefs
public import OAI.NumberTheory.Langlands.MGL.Height

/-!
# Weights of diagonal elements

Comparisons between `diagWeight` and `localHeight`.
-/

public section

namespace OAI.NumberTheory.Langlands.MGL

open scoped Matrix.Norms.Elementwise

variable {n : ℕ} {K : Type} [NontriviallyNormedField K]
variable (a : Fin n → Kˣ)

variable [LocalFld K]

lemma norm_le_diagWeight (i : Fin n) : ‖(a i : K)‖ ≤ diagWeight a := by
  rcases le_total ‖(a i : K)‖ 1 with h | h
  · exact h.trans (one_le_diagWeight _)
  refine le_trans ?_ (uvol_le_diagWeight a i)
  rw [uvol_eq_modulus, coe_modulus]
  exact le_self_pow₀ h (absDegree_pos K).ne'

lemma localHeight_diag_le : localHeight (diag a) ≤ diagWeight a := by
  rw [localHeight_diag, max_le_iff, max_le_iff]
  refine ⟨one_le_diagWeight _, (pi_norm_le_iff_of_nonneg (diagWeight_pos _).le).mpr
    (norm_le_diagWeight _), ?_⟩
  rw [← diagWeight_inv]
  exact (pi_norm_le_iff_of_nonneg (diagWeight_pos _).le).mpr (norm_le_diagWeight a⁻¹)

lemma diagWeight_le_height :
    diagWeight a ≤ localHeight (diag a) ^ (absDegree K * n) := by
  have h (b : Fin n → Kˣ) (i) : uvol (b i) ≤ localHeight (diag b) ^ absDegree K := by
    rw [uvol_eq_modulus, coe_modulus]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    simpa using entry_le_localHeight (diag b) i i
  calc
    _ ≤ ∏ _ : Fin n, localHeight (diag a) ^ absDegree K := by
      refine Finset.prod_le_prod₀
        (fun _ _ => zero_le_one.trans (max_inv_ge_one (uvol_pos _))) (fun i _ => ?_)
      refine max_le (h a i) ?_
      simpa using h a⁻¹ i
    _ = _ := by simp [pow_mul]

omit [LocalFld K] in
lemma localHeight_maxK (k : maxK n K) : localHeight k.1 = 1 := by
  refine le_antisymm ((localHeight_le_iff _).mpr ⟨le_rfl, ?_, ?_⟩) (one_le_localHeight _)
  · exact (Matrix.norm_le_iff zero_le_one).mpr (norm_le_one_of_mem_maxK k.2)
  · exact (Matrix.norm_le_iff zero_le_one).mpr (norm_le_one_of_mem_maxK (k⁻¹).2)

omit [LocalFld K] in
lemma localHeight_diag_iwasawa (u : unip n K) (k : maxK n K) :
    localHeight (diag a) ≤ ((n : ℝ) + 1) * localHeight (u.1 * diag a * k.1) := by
  calc
    _ ≤ localHeight (u.1 * diag a) := by
      rw [localHeight_diag, max_le_iff, max_le_iff,
        pi_norm_le_iff_of_nonneg (localHeight_nonneg _),
        pi_norm_le_iff_of_nonneg (localHeight_nonneg _)]
      refine ⟨one_le_localHeight _, fun i => ?_, fun i => ?_⟩
      · have := entry_le_localHeight (u.1 * diag a) i i
        simpa [diag_of_mem_unip u.2] using this
      · rw [← localHeight_inv, mul_inv_rev, ← map_inv]
        have := entry_le_localHeight (diag a⁻¹ * (u⁻¹).1) i i
        rw [Units.val_mul, val_diag, Matrix.diagonal_mul,
          diag_of_mem_unip (u⁻¹).2, mul_one] at this
        exact this
    _ ≤ _ := by
      simpa [localHeight_maxK] using localHeight_mul_le (u.1 * diag a * k.1) (k.1)⁻¹

end OAI.NumberTheory.Langlands.MGL
