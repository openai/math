module

public import OAI.RingTheory.LogValuation.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Valuation.ExtendToLocalization

/-!
# Extending logarithmic valuations to a localization

* `v.extendLocalization S hS B` extends to any model `B` of `S⁻¹A` given `hS : ∀ x ∈ S, v x ≠ ⊥`.
* `v.extendFraction B` extends a faithful valuation to the fraction field.
* `localization_ext` and `fraction_ext`: extension uniqueness.

Wraps Mathlib's `Valuation.extendToLocalization`.
-/

@[expose] public section

namespace OAI.RingTheory.LogValuation

open scoped nonZeroDivisors

variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
variable {A k : Type*} [CommRing A] [Field k]

section
variable {S : Submonoid A} {B : Type*} [CommRing B] [Algebra A B]

theorem map_localization_mk' [IsLocalization S B] (v : LogValuation B Γ) (x : A) (y : S) :
    v (IsLocalization.mk' B x y) =
      v (algebraMap A B x) + ↑(-v.value (algebraMap A B y)) := by
  have h := v.ne_bot_of_isUnit (IsLocalization.map_units B y)
  apply (WithBot.add_right_inj h).mp
  rw [← v.map_mul, IsLocalization.mk'_spec, add_assoc,
    v.eq_value_of_ne_bot h, ← WithBot.coe_add, neg_add_cancel, WithBot.coe_zero, add_zero]

variable (S)

/-- Uniqueness of extension to a localization. -/
theorem localization_ext [IsLocalization S B] {v w : LogValuation B Γ}
    (h : ∀ x, v (algebraMap A B x) = w (algebraMap A B x)) : v = w := by
  ext b
  obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective S b
  change v (IsLocalization.mk' B x y) = w (IsLocalization.mk' B x y)
  rw [map_localization_mk', map_localization_mk']
  simp only [value, h]

variable (A)

/-- Uniqueness of extension to a fraction field. -/
theorem fraction_ext [IsFractionRing A B] {v w : LogValuation B Γ}
    (h : ∀ x, v (algebraMap A B x) = w (algebraMap A B x)) : v = w :=
  localization_ext A⁰ h

end

section
variable (v : LogValuation A Γ) (S : Submonoid A) (hS : ∀ x ∈ S, v x ≠ ⊥)
  (B : Type*) [CommRing B] [Algebra A B] [IsLocalization S B]

/-- The extension to a localization at elements with non-bottom value. -/
noncomputable def extendLocalization : LogValuation B Γ :=
  ofValuation (v.toValuation.extendToLocalization (S := S) (fun x hx => hS x hx) B)

@[simp]
theorem extendLocalization_algebraMap (x : A) :
    v.extendLocalization S hS B (algebraMap A B x) = v x :=
  v.toValuation.extendToLocalization_apply_map_apply (S := S) (fun x hx => hS x hx) B x

@[simp]
theorem comap_extendLocalization :
    (v.extendLocalization S hS B).comap (algebraMap A B) = v := by
  ext
  rw [comap_apply, extendLocalization_algebraMap]

@[simp]
theorem extendLocalization_value_algebraMap (x : A) :
    (v.extendLocalization S hS B).value (algebraMap A B x) = v.value x := by
  simp only [value, extendLocalization_algebraMap]

theorem extendLocalization_mk' (x : A) (y : S) :
    v.extendLocalization S hS B (IsLocalization.mk' B x y) =
      v x + ↑(-v.value y) := by
  rw [map_localization_mk', extendLocalization_algebraMap, extendLocalization_value_algebraMap]

instance [Algebra k A] [Algebra k B] [IsScalarTower k A B] [v.Trivial k] :
    (v.extendLocalization S hS B).Trivial k where
  eq_zero' c hc := by
    rw [IsScalarTower.algebraMap_apply k A B, extendLocalization_algebraMap, v.trivial hc]

instance [v.Faithful] : (v.extendLocalization S hS B).Faithful where
  eq_bot_iff' {b} := by
    refine ⟨?_, by rintro rfl; exact LogValuation.map_zero _⟩
    obtain ⟨⟨x, y⟩, rfl⟩ := IsLocalization.mk'_surjective S b
    change v.extendLocalization S hS B (IsLocalization.mk' B x y) = ⊥ →
      IsLocalization.mk' B x y = 0
    rw [extendLocalization_mk', WithBot.add_eq_bot, or_iff_left WithBot.coe_ne_bot, v.eq_bot_iff]
    rintro rfl
    exact IsLocalization.mk'_zero _

end

section
variable (v : LogValuation A Γ) [v.Faithful]
  (B : Type*) [CommRing B] [Algebra A B] [IsFractionRing A B]

theorem ne_bot_of_nonZeroDivisors (x : A) (hx : x ∈ A⁰) : v x ≠ ⊥ := by
  have : Nontrivial A := by
    refine ⟨0, 1, fun h => (WithBot.coe_ne_bot (a := (0 : Γ))) ?_⟩
    rw [WithBot.coe_zero, ← v.map_one, ← h, v.map_zero]
  exact v.ne_bot (nonZeroDivisors.ne_zero hx)

/-- The extension to a fraction field. -/
noncomputable def extendFraction : LogValuation B Γ :=
  v.extendLocalization A⁰ v.ne_bot_of_nonZeroDivisors B

@[simp]
theorem extendFraction_algebraMap (x : A) :
    v.extendFraction B (algebraMap A B x) = v x :=
  v.extendLocalization_algebraMap _ _ _ _

@[simp]
theorem comap_extendFraction :
    (v.extendFraction B).comap (algebraMap A B) = v :=
  v.comap_extendLocalization _ _ _

@[simp]
theorem extendFraction_value_algebraMap (x : A) :
    (v.extendFraction B).value (algebraMap A B x) = v.value x :=
  v.extendLocalization_value_algebraMap _ _ _ _

instance [Algebra k A] [Algebra k B] [IsScalarTower k A B] [v.Trivial k] :
    (v.extendFraction B).Trivial k := by
  unfold extendFraction
  infer_instance

instance : (v.extendFraction B).Faithful := by
  unfold extendFraction
  infer_instance

end

end OAI.RingTheory.LogValuation
