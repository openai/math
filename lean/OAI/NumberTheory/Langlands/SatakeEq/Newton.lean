module

public import OAI.NumberTheory.Langlands.SatakeEq.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
import OAI.NumberTheory.Langlands.Newton
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Satake equations in a commutative algebra

If the power sums of n units coincide with the Satake power sums in the first n
places, all elementary symmetric expressions agree, units satisfy the Satake
polynomial, and all power sums agree.
-/

@[expose] public noncomputable section

open Polynomial

namespace OAI.NumberTheory.Langlands.SatakeEq

open Extensions

def poly (s : Multiset ℂ) : ℂ[X] := (s.map fun z ↦ X - C z).prod

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]

structure PowerData (s : Multiset ℂ) (u : Fin n → Aˣ) : Prop where
  card : s.card = n
  nonzero : 0 ∉ s
  power (k : ℕ) (hk : 0 < k) (hle : k ≤ n) :
    ∑ i, (u i : A) ^ k = algebraMap ℂ A (s.powerSum k)

namespace PowerData

variable {s : Multiset ℂ} {u : Fin n → Aˣ} (h : PowerData s u)

local notation "U" => (Finset.univ.val.map (fun i ↦ (u i : A)))
local notation "S" => (s.map (algebraMap ℂ A))

include h

private lemma cards : (U).card = (S).card := by simp [h.card]

private lemma esymm (k : ℕ) : (U).esymm k = (S).esymm k := by
  by_cases hk : n < k
  · rw [Multiset.esymm_of_card_lt, Multiset.esymm_of_card_lt] <;> simp [h.card, hk]
  apply Multiset.esymm_eq_of_powerSum_eq_of_regular
  · intro i hi _
    have hi' : IsUnit (i : ℂ) := isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hi.ne')
    simpa using (hi'.map (algebraMap ℂ A)).isRegular.left
  · intro i hi hle
    rw [Multiset.powerSum_map s, Multiset.powerSum, Multiset.map_map]
    exact h.power i hi (by omega)

theorem annihilates (i : Fin n) : aeval (u i : A) (poly s) = 0 := by
  have e : ((U).map fun x ↦ X - C x).prod = ((S).map fun x ↦ X - C x).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm, h.cards]
    simp only [h.esymm]
  rw [aeval_def, ← eval_map]
  have e' : (poly s).map (algebraMap ℂ A) = ((S).map fun x ↦ X - C x).prod := by
    simp only [poly, Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def,
      Polynomial.map_sub, map_X, map_C]
  rw [e', ← e, eval_multiset_prod, Multiset.map_map, Multiset.map_map]
  exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨i, by simp, by simp⟩)

lemma all_power (k : ℕ) :
    ∑ i, (u i : A) ^ k = algebraMap ℂ A (s.powerSum k) := by
  have e := Multiset.powerSum_eq_of_esymm_eq U S h.cards h.esymm k
  rw [Multiset.powerSum_map s, Multiset.powerSum, Multiset.map_map] at e
  exact e

local notation "Ui" => (Finset.univ.val.map (fun i ↦ Units.val ((u i)⁻¹ : Aˣ)))
local notation "Si" => (s.map (fun z ↦ algebraMap ℂ A z⁻¹))

private lemma inv_esymm (k : ℕ) : (Ui).esymm k = (Si).esymm k := by
  by_cases hk : n < k
  · rw [Multiset.esymm_of_card_lt, Multiset.esymm_of_card_lt] <;> simp [h.card, hk]
  have hp : IsUnit (S).prod := by
    rw [← map_multiset_prod]
    exact (isUnit_iff_ne_zero.mpr (Multiset.prod_eq_zero_iff.not.mpr h.nonzero)).map _
  have e : (U).prod = (S).prod := by
    rw [← Multiset.esymm_card, ← Multiset.esymm_card, h.esymm, h.cards]
  apply hp.isRegular.left
  change (S).prod * _ = (S).prod * _
  rw [← e, Multiset.prod_mul_esymm_reciprocal (l := n-k),
    e, Multiset.prod_mul_esymm_reciprocal (l := n-k), h.esymm]
  · exact fun z hz ↦ by rw [← map_mul, mul_inv_cancel₀ (by rintro rfl; exact h.nonzero hz), map_one]
  · rw [h.card]; omega
  · simp
  · simpa using Nat.add_sub_of_le (le_of_not_gt hk)

lemma zpower (k : ℤ) :
    ∑ i, Units.val (u i ^ k) = algebraMap ℂ A (s.zpowerSum k) := by
  obtain (⟨k,rfl⟩|⟨k,rfl⟩) : (∃ n : ℕ, k = n) ∨ (∃ n : ℕ, k = -(n : ℤ)) := by
    rcases le_total 0 k with hk|hk
    · exact .inl ⟨_, (Int.toNat_of_nonneg hk).symm⟩
    · exact .inr ⟨(-k).toNat,by omega⟩
  · simpa using h.all_power k
  · have e := Multiset.powerSum_eq_of_esymm_eq Ui Si (by simp [h.card]) h.inv_esymm k
    rw [Multiset.powerSum, Multiset.powerSum, Multiset.map_map, Multiset.map_map] at e
    simp only [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val,
      Multiset.zpowerSum, map_multiset_sum, Multiset.map_map, Function.comp_def, map_pow]
    exact e

end PowerData
end OAI.NumberTheory.Langlands.SatakeEq
