module

public import OAI.RingTheory.LogValuation.Basic

/-!
# Trivial valuation

`LogValuation.trivialValuation A Γ` for a domain `A`, and criterion for a valuation on
a field to be trivial.
-/

@[expose] public section

namespace OAI.RingTheory.LogValuation

noncomputable section

variable {A k Γ : Type*} [CommRing A] [Field k]
  [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

section Trivial

open WithZero

variable [IsDomain A]

variable (A Γ) in
/-- The trivial valuation; zero on nonzero elements. -/
def trivialValuation : LogValuation A Γ := by
  classical
  exact ofValuation 1

instance : (trivialValuation A Γ).Faithful where
  eq_bot_iff' := by
    classical
    exact Valuation.one_apply_eq_zero_iff (Γ₀ := Γᵐ⁰)

theorem trivialValuation_apply_of_ne_zero {x : A} (hx : x ≠ 0) : trivialValuation A Γ x = 0 := by
  classical
  exact (Valuation.one_apply_eq_one_iff (Γ₀ := Γᵐ⁰)).mpr hx

@[simp] theorem trivialValuation_value (x : A) : (trivialValuation A Γ).value x = 0 := by
  by_cases hx : x = 0
  · rw [hx, value_zero]
  exact value_eq _ (trivialValuation_apply_of_ne_zero hx)

@[simp] theorem trivialValuation_nonpos (x : A) : trivialValuation A Γ x ≤ 0 := by
  simpa using (trivialValuation A Γ).le_value x

instance [Algebra k A] : (trivialValuation A Γ).Trivial k where
  eq_zero' _ hc := trivialValuation_apply_of_ne_zero ((map_ne_zero _).mpr hc)

theorem eq_trivialValuation_iff (v : LogValuation A Γ) :
    v = trivialValuation A Γ ↔ ∀ x, x ≠ 0 → v x = 0 := by
  refine ⟨by rintro rfl _ hx; exact trivialValuation_apply_of_ne_zero hx, fun h => ?_⟩
  ext x
  by_cases hx : x = 0
  · simp [hx]
  rw [h x hx, trivialValuation_apply_of_ne_zero hx]

theorem eq_trivialValuation_iff_value (v : LogValuation A Γ) [v.Faithful] :
    v = trivialValuation A Γ ↔ ∀ x, v.value x = 0 := by
  constructor
  · intro h
    simp [h]
  exact fun h => v.eq_trivialValuation_iff.mpr fun _ hx => by rw [v.eq_value hx, h, WithBot.coe_zero]

end Trivial

theorem trivial_iff_comap_eq_trivialValuation [Algebra k A] (v : LogValuation A Γ) :
    v.Trivial k ↔ v.comap (algebraMap k A) = trivialValuation k Γ := by
  rw [eq_trivialValuation_iff]
  exact ⟨fun _ _ hc => v.trivial hc, fun h => ⟨h⟩⟩

theorem eq_trivialValuation_iff_nonpos (v : LogValuation k Γ) :
    v = trivialValuation k Γ ↔ ∀ x, v x ≤ 0 := by
  refine ⟨by rintro rfl; exact trivialValuation_nonpos, fun h => v.eq_trivialValuation_iff.mpr fun x hx => ?_⟩
  refine (h _).antisymm ?_
  simpa [← v.map_mul, hx] using add_le_add (h (x⁻¹)) (le_refl (v x))

theorem trivial_iff_nonpos [Algebra k A] (v : LogValuation A Γ) :
    v.Trivial k ↔ ∀ c, v (algebraMap k A c) ≤ 0 :=
  v.trivial_iff_comap_eq_trivialValuation.trans (eq_trivialValuation_iff_nonpos _)

end

end OAI.RingTheory.LogValuation
