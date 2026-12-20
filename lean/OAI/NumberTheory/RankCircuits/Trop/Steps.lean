module

public import OAI.NumberTheory.RankCircuits.Trop.MagCert

/-! Small logical and sign rules. -/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Tropic.Step

open OAI.NumberTheory.RankCircuits.Growth

variable (k : Kit)

-- Wrappers to facilitate creation of numerical variables.
def zero : k.K := 0
def one : k.K := 1
def two : k.K := 2
def cost (g : k.K) := scale g

variable (x y z : k.K)

theorem sign_cover : ¬ 0 ≤ x → x ≤ 0 := le_of_not_ge

theorem sign_zero : 0 ≤ x → x ≤ 0 → x = 0 := fun h g => le_antisymm g h

theorem of_zero (m : Bool) : x = 0 → Good k true m x := by
  intro h; rw [h]; cases m <;> exact le_rfl

theorem pos_one : ¬ (1:k.K) ≤ 0 := not_le.mpr zero_lt_one

theorem prod_links (h : x*y = z) : z = 0 ↔ x = 0 ∨ y = 0 :=
  h ▸ mul_eq_zero

theorem prod_left (h : x*y = z) : x = 0 → z = 0 :=
  fun e => (prod_links k x y z h).mpr (.inl e)

theorem prod_right (h : x*y = z) : y = 0 → z = 0 :=
  fun e => (prod_links k x y z h).mpr (.inr e)

theorem prod_nz (h : x*y = z) : ¬ x = 0 → ¬ y = 0 → ¬ z = 0 := by
  rw [← h]; exact mul_ne_zero

theorem prod_sign (h : x*y = z) (m n : Bool) :
    Good k true m x → Good k true n y → Good k true (m ^^ n) z := by
  rw [← h]; cases m <;> cases n
  · exact mul_nonneg
  · exact mul_nonpos_of_nonneg_of_nonpos
  · exact mul_nonpos_of_nonpos_of_nonneg
  · exact mul_nonneg_of_nonpos_of_nonpos

theorem square (h : x*x = y) : 0 ≤ y := h ▸ mul_self_nonneg _

theorem inv_good (h : x⁻¹ = y) (s m : Bool) : Good k s m y ↔ Good k s m x := by
  rw [← h]
  cases s with
  | false => exact inv_eq_zero
  | true =>
    cases m
    · exact inv_nonneg
    · exact inv_nonpos

theorem pow_zero_link (n : Nat) (h : x^(n+1) = y) : y = 0 ↔ x = 0 := by
  rw [← h]; exact pow_eq_zero_iff (Nat.succ_ne_zero _)

theorem pow_even (n : Nat) (h : x^(n+n) = y) : 0 ≤ y :=
  h ▸ Even.pow_nonneg ⟨n,rfl⟩ _

theorem pow_odd (n : Nat) (h : x^(2*n+1) = y) (m : Bool) :
    Good k true m y ↔ Good k true m x := by
  rw [← h]
  have o : Odd (2*n+1) := ⟨n,rfl⟩
  cases m
  · exact o.pow_nonneg_iff
  · exact o.pow_nonpos_iff

theorem cmp_z (g x y : k.K) (h : ¬ Cmp k g x y) : ¬ x = 0 := Much.nonzero h

theorem cmp_link (g x y : k.K) (h : Cmp k g x y) : ¬ x = 0 → ¬ y = 0 := Grow.nonzero h

theorem promo_cmp (m : Bool) (p : Promo k m x y) : Cmp k 2 x y := p.1

theorem promo_sign (m : Bool) (p : Promo k m x y) : ¬ Good k true m y := p.2

theorem promo_intro (m : Bool) : Cmp k 2 x y → ¬ Good k true m y → Promo k m x y :=
  fun p q => ⟨p,q⟩

theorem cost_pos : ¬ cost k x ≤ 0 := not_le.mpr (scale_pos _)

theorem cost_lb : Cmp k 2 x (cost k x) :=
  Grow.of_abs_le (by rw [cost, abs_of_pos (scale_pos x)]; exact le_max_right _ _)

theorem cost_ub : ¬ Cmp k 2 (cost k x) 1 → Cmp k 2 (cost k x) x := by
  intro h
  rcases le_total |x| 2 with h' | h'
  · exfalso; apply h
    have : cost k x = scale 2 := by simp [cost, scale, max_eq_left h']
    rw [this]
    exact Grow.scale_self _
  · exact Grow.of_abs_le (by simp [cost, scale, max_eq_right h'])

end OAI.NumberTheory.RankCircuits.Tropic.Step
