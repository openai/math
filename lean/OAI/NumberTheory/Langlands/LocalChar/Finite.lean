module

public import OAI.NumberTheory.Langlands.LocalChar.Unramified
public import OAI.NumberTheory.Langlands.Uniformizer

/-!
# Nonarchimedean characters and Euler roots
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {χ η : LocalChar K}

theorem Unramified.apply_eq_of_isUnif (h : χ.Unramified) {π : Kˣ} (hπ : IsUnif (π : K)) :
    χ π = χ (uniformizer K) :=
  h.eq_of_norm_eq hπ.norm_eq

theorem Unramified.apply_eq (h : χ.Unramified) (x : Kˣ) :
    χ x = χ (uniformizer K) ^ ordInt (x : K) := by
  rw [← map_zpow]
  apply h.eq_of_norm_eq
  rw [Units.val_zpow_eq_zpow_val, norm_zpow]
  exact (isUnif_uniformizer K).norm_eq_zpow x.ne_zero

theorem Unramified.ext (h : χ.Unramified) (h' : η.Unramified)
    (e : χ (uniformizer K) = η (uniformizer K)) : χ = η :=
  ContinuousMonoidHom.ext fun x ↦ by rw [h.apply_eq x, h'.apply_eq x, e]

variable (K)

theorem log_modulus_uniformizer_neg : Real.log (modulus K (uniformizer K)) < 0 := by
  apply Real.log_neg (modulus_pos K _)
  rw [coe_modulus]
  exact pow_lt_one₀ (norm_nonneg _) (norm_uniformizer_lt_one K) (absDegree_pos K).ne'

theorem normPow_log_uniformizer (z : ℂˣ) :
    normPow K (Complex.log z / Real.log (modulus K (uniformizer K))) (uniformizer K) = z := by
  apply Units.ext
  rw [coe_normPow, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr
    (log_modulus_uniformizer_neg K).ne), Complex.exp_log z.ne_zero]

/-- Unramified character with prescribed value on uniformizers. -/
def unram (z : ℂˣ) : LocalChar K :=
  normPow K (Complex.log z / Real.log (modulus K (uniformizer K)))

@[simp] theorem unramified_unram (z : ℂˣ) : (unram K z).Unramified := unramified_normPow _

@[simp] theorem unram_uniformizer (z : ℂˣ) : unram K z (uniformizer K) = z :=
  normPow_log_uniformizer _ _

variable {K}

theorem unram_apply (z : ℂˣ) (x : Kˣ) :
    unram K z x = z ^ ordInt (x : K) := by rw [(unramified_unram K z).apply_eq, unram_uniformizer]

theorem Unramified.eq_unram (h : χ.Unramified) : χ = unram K (χ (uniformizer K)) :=
  h.ext (unramified_unram K _) (unram_uniformizer K _).symm

open Classical in
/-- The multiset of Euler roots. -/
def roots (χ : LocalChar K) : Multiset ℂ :=
  if χ.Unramified then {(χ (uniformizer K) : ℂ)} else 0

theorem Unramified.roots_eq (h : χ.Unramified) :
    χ.roots = {(χ (uniformizer K) : ℂ)} := ite_eq_left h

theorem roots_eq_zero (h : ¬ χ.Unramified) : χ.roots = 0 := ite_eq_right h

theorem mem_roots {z : ℂ} : z ∈ χ.roots ↔ χ.Unramified ∧ z = χ (uniformizer K) := by
  unfold roots
  split <;> simp_all

theorem ne_zero_of_mem_roots {z : ℂ} (h : z ∈ χ.roots) : z ≠ 0 := by
  rw [(mem_roots.mp h).2]; exact Units.ne_zero _

theorem card_roots_le (χ : LocalChar K) : χ.roots.card ≤ 1 := by
  unfold roots
  split <;> simp

theorem roots_mul (χ : LocalChar K) (h : η.Unramified) :
    (χ * η).roots = χ.roots.map ((η (uniformizer K) : ℂ) * ·) := by
  by_cases g : χ.Unramified
  · rw [(g.mul h).roots_eq, g.roots_eq, ContinuousMonoidHom.mul_apply, Units.val_mul,
      Multiset.map_singleton, mul_comm]
  · rw [roots_eq_zero ((unramified_mul_iff_left h).not.mpr g), roots_eq_zero g,
      Multiset.map_zero]

theorem roots_inv (χ : LocalChar K) :
    χ⁻¹.roots = χ.roots.map (·⁻¹) := by
  by_cases h : χ.Unramified
  · simp [h.inv.roots_eq, h.roots_eq, ContinuousMonoidHom.inv_apply]
  · rw [roots_eq_zero (unramified_inv.not.mpr h), roots_eq_zero h, Multiset.map_zero]

theorem roots_inv_of_isUnitary (h : χ.IsUnitary) :
    χ⁻¹.roots = χ.roots.map (starRingEnd ℂ) := by
  rw [roots_inv]
  apply Multiset.map_congr rfl
  intro z hz
  rw [(mem_roots.mp hz).2]; exact Complex.inv_eq_conj (h _)

end OAI.NumberTheory.Langlands.LocalChar
