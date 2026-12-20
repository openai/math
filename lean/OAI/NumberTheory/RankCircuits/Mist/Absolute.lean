module
public import OAI.NumberTheory.RankCircuits.Mist.Rules
public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Algebra.Order.AbsoluteValue.Basic

/-! Mist trigger rules for `v x`, where `v` is an absolute value on a field. -/

public section

namespace OAI.NumberTheory.RankCircuits.Mist

variable {K : Type*} [Field K] (v : AbsoluteValue K ℝ) (x y : K)

class Ultra : Prop where
  na : IsNonarchimedean v

namespace Abs

@[mist_rule rhs] lemma basic : 0 ≤ v x ∧ (v x = 0 ↔ x = 0) :=
  ⟨v.nonneg _, v.eq_zero⟩
@[mist_rule] lemma zero : v 0 = 0 := map_zero _
@[mist_rule] lemma one : v 1 = 1 := map_one _
@[mist_rule] lemma neg : v (-x) = v x := v.map_neg _
@[mist_rule] lemma mul : v (x*y) = v x * v y := map_mul _ _ _
@[mist_rule] lemma div : v (x/y) = v x / v y := map_div₀ _ _ _
@[mist_rule] lemma inv : v x⁻¹ = (v x)⁻¹ := map_inv₀ _ _
@[mist_rule] lemma pow (n : ℕ) : v (x^n) = v x ^ n := map_pow _ _ _
@[mist_rule] lemma zpow (n : ℤ) : v (x^n) = v x ^ n := map_zpow₀ _ _ _

end Abs

namespace Ultra

variable [Ultra v]

@[mist_rule] lemma nat (n : ℕ) : v (n:K) ≤ 1 := na.apply_natCast_le_one (by simp) (map_one _)
@[mist_rule] lemma int (n : ℤ) : v (n:K) ≤ 1 := na.apply_intCast_le_one (by simp) (map_one _) v.map_neg
@[mist_rule] lemma num (n : ℕ) [Nat.AtLeastTwo n] : v (OfNat.ofNat n) ≤ 1 :=
  nat v n

@[mist_rule] lemma add :
    (v (x+y) ≤ v x ∨ v y = v (x+y)) ∧
    (v y ≤ v (x+y) ∨ v x = v y) ∧
    (v x ≤ v y ∨ v (x+y) = v x) := by
  rcases eq_or_ne (v x) (v y) with h | h
  · exact ⟨.inl ((na x y).trans (by rw [h]; exact max_le le_rfl le_rfl)),.inr h,.inl h.le⟩
  · rw [na.add_eq_max_of_ne v.map_neg h]
    rcases le_total (v x) (v y) with e|e
    · rw [max_eq_right e]
      exact ⟨.inr rfl,.inl le_rfl,.inl e⟩
    · rw [max_eq_left e]
      exact ⟨.inl le_rfl,.inl e,.inr rfl⟩

@[mist_rule] lemma sub :
    (v (x-y) ≤ v x ∨ v y = v (x-y)) ∧
    (v y ≤ v (x-y) ∨ v x = v y) ∧
    (v x ≤ v y ∨ v (x-y) = v x) := by
  simpa only [sub_eq_add_neg,v.map_neg] using add v x (-y)

end Ultra
end OAI.NumberTheory.RankCircuits.Mist
