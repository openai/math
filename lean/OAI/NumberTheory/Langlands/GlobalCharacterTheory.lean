module

public import OAI.NumberTheory.Langlands.Adele.GlobalStdCharacter
public import OAI.NumberTheory.Langlands.AddCharacter.IsGlobal.Annihilator
public import OAI.NumberTheory.Langlands.AddCharacter.Conductor
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import OAI.NumberTheory.Langlands.ConductorStd
import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.FinPlace.Different

/-!
# Global character classification and conductor formulas
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

variable (K)

theorem discr_eq_prod_conductor :
    |(discr K : ℝ)| = ∏ᶠ v : FinPlace K, (v.q : ℝ) ^ (stdCharacter v.Comp).conductor := by
  rw [← Int.cast_abs, ← Nat.cast_natAbs, FinPlace.natAbs_discr, Nat.cast_finprod']
  simp only [Nat.cast_pow, conductor_stdCharacter, zpow_natCast]

theorem eventually_conductor_stdCharacter :
    ∀ᶠ v : FinPlace K in cofinite, (stdCharacter v.Comp).conductor = 0 := by
  filter_upwards [FinPlace.eventually_absDiffExp K] with v hv
  rw [conductor_stdCharacter, hv, Int.ofNat_zero]

theorem Adele.scale_surjective_stdCharacter :
    Function.Surjective (Adele.stdCharacter K).scale := by
  intro χ
  choose a ha using (fun v : Place K =>
    AddCharacter.scale_surjective (Langlands.stdCharacter_ne_one v.Comp) (χ.loc v))
  have hm : ∀ᶠ v in cofinite, a v ∈ v.ring := by
    rw [Place.eventually_iff_finite]
    filter_upwards [Place.eventually_iff_finite.mp χ.eventually_loc,
      FinPlace.eventually_absDiffExp K] with v hv hd
    change a v ∈ integers v.Comp
    rw [mem_integers_iff]
    rw [← ha] at hv
    have := (stdCharacter_dual v.Comp (a v)).mp hv
    simpa [hd] using this
  refine ⟨⟨a, hm⟩, AddCharacter.ext_loc fun v => ?_⟩
  erw [AddCharacter.scale_loc, Adele.stdCharacter_loc]
  exact ha v

variable {K}

namespace AddCharacter.IsGlobal

variable {ψ : AddCharacter (Adele K)} (h : ψ.IsGlobal)

include h

private theorem of_surjective (hs : Function.Surjective ψ.scale)
    {χ : AddCharacter (Adele K)} (hχ : χ.IsGlobal) :
    ∃ a : Kˣ, ψ.scale (algebraMap K _ (a : K)) = χ := by
  obtain ⟨x, rfl⟩ := hs χ
  obtain ⟨a, rfl⟩ := h.annihilator hχ.2
  have ha : a ≠ 0 := by
    rintro rfl
    exact hχ.1 (by simp)
  exact ⟨Units.mk0 a ha, rfl⟩

theorem scale_surjective : Function.Surjective ψ.scale := by
  obtain ⟨a, rfl⟩ := of_surjective (Adele.stdCharacter_isGlobal K)
    (Adele.scale_surjective_stdCharacter K) h
  intro χ
  obtain ⟨x, rfl⟩ := Adele.scale_surjective_stdCharacter K χ
  refine ⟨algebraMap K _ (↑a⁻¹ : K) * x, ?_⟩
  rw [scale_scale, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem exists_scale {χ : AddCharacter (Adele K)} (hχ : χ.IsGlobal) :
    ∃ a : Kˣ, ψ.scale (algebraMap K _ (a : K)) = χ :=
  of_surjective h h.scale_surjective hχ

theorem scale_injective : Function.Injective ψ.scale := by
  intro x y he
  by_contra hn
  apply h.scale_ne_one (sub_ne_zero.mpr hn)
  rw [sub_eq_add_neg, scale_add, scale_neg, he, mul_inv_cancel]

theorem eventually_conductor_eq_zero :
    ∀ᶠ v : FinPlace K in cofinite, (ψ.loc v).conductor = 0 := by
  obtain ⟨a, rfl⟩ := (Adele.stdCharacter_isGlobal K).exists_scale h
  filter_upwards [FinPlace.eventually_absDiffExp K,
    Place.eventually_iff_finite.mp (Place.eventually_abv_eq_one a.ne_zero)] with v hv ha
  have hm : algebraMap K v.Comp a ≠ 0 := (map_ne_zero _).mpr a.ne_zero
  rw [scale_loc, Adele.stdCharacter_loc, Adele.algebraMap_apply,
    conductor_stdCharacter_scale _ hm, hv, Int.ofNat_zero, zero_add,
    ← WithTop.coe_eq_coe, coe_ordInt hm, WithTop.coe_zero, ord_eq_zero,
    v.toPlace.norm_algebraMap, ha]

end AddCharacter.IsGlobal
end OAI.NumberTheory.Langlands
