module

public import OAI.NumberTheory.Langlands.CoefficientIntegral

/-!
# Prime divisibility
-/

public section

namespace OAI.NumberTheory.Langlands

variable {p ℓ : ℕ} [Fact p.Prime] [Fact ℓ.Prime]

lemma norm_primeCast_of_ne (h : p ≠ ℓ) : ‖(ℓ : QpBar p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] (QpBar p)), norm_algebraMap, norm_one, mul_one,
    Padic.norm_natCast_eq_one_iff]
  exact (Nat.coprime_primes Fact.out Fact.out).mpr h

lemma norm_primeCast : ‖(ℓ : QpBar ℓ)‖ = (ℓ : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[ℓ] (QpBar ℓ)), norm_algebraMap, norm_one, mul_one,
    Padic.norm_p]

lemma isIntegral_div_prime {x : QpBar p} (hx : IsIntegral ℤ x)
    (h : ∀ τ : QpBar p →+* QpBar ℓ, ‖τ x‖ ≤ (ℓ : ℝ)⁻¹) :
    IsIntegral ℤ (x / ℓ) := by
  have hℓ : 0 < (ℓ : ℝ) := by exact_mod_cast (Fact.out : ℓ.Prime).pos
  apply isIntegral_of_padic_le_one
  · rw [div_eq_mul_inv, ← map_natCast (algebraMap ℚ (QpBar p)), ← map_inv₀]
    exact (hx.tower_top (A := ℚ)).isAlgebraic.mul (isAlgebraic_algebraMap _)
  intro q _ τ
  rw [map_div₀, map_natCast, norm_div]
  obtain rfl | hne := eq_or_ne q ℓ
  · rw [norm_primeCast, div_le_one (inv_pos.mpr hℓ)]
    exact h τ
  rw [norm_primeCast_of_ne hne, div_one]
  exact norm_le_one_of_integer (hx.map τ.toIntAlgHom)

/-- At a split coefficient prime, non-divisibility means being a unit somewhere. -/
lemma exists_unit_of_nondiv {x : QpBar p} (hx : IsIntegral ℤ x)
    (hs : ∀ τ : QpBar p →+* QpBar ℓ, τ x ∈ Set.range (algebraMap ℚ_[ℓ] (QpBar ℓ)))
    (h : ¬IsIntegral ℤ (x / ℓ)) :
    ∃ τ : QpBar p →+* QpBar ℓ, ‖τ x‖ = 1 := by
  by_contra! hn
  apply h
  apply isIntegral_div_prime hx
  intro τ
  have hlt := (norm_le_one_of_integer (hx.map τ.toIntAlgHom)).lt_of_ne (hn τ)
  change ‖τ x‖ < 1 at hlt
  obtain ⟨y, hy⟩ := hs τ
  rw [← hy, norm_algebraMap, norm_one, mul_one] at hlt ⊢
  simpa using (y.norm_lt_pow_iff_norm_le_pow_sub_one 0).mp (by simpa using hlt)

end OAI.NumberTheory.Langlands
