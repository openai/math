module

public import OAI.NumberTheory.Langlands.LatticeModifications.MintRaw
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Calendar

/-!
## Compatible seasons for deals and pricing

Geometric Frobenius orders eventually dominate the linear-size
allowance with the stronger square-root restriction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crochet

open Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}

lemma eventually_deal_size (l : S.Scope p) :
    ∀ᶠ D : ℕ in atTop, l.perm ^ D = 1 →
      let b := D * sleeve S + 5
      Deal l D b (4 * (D * sleeve S) + 5) ∧ l.MeterSize b D := by
  let K : ℝ := 10 * (2 * sleeve S + 11)
  have lg := (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) 2
    (show 1 < (p.val : ℝ) by exact_mod_cast p.property.one_lt)).const_mul_left (K^2)
  filter_upwards [eventually_ge_atTop 1,lg.eventuallyLE] with D pos h perm
  intro b
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    ← mul_pow] at h
  have larg : (10 * (2*b+1 : ℝ))^2 ≤ (p.val : ℝ)^D := by
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) h
    unfold b K
    push_cast
    linarith [show 1 ≤ (D : ℝ) by exact_mod_cast pos]
  refine ⟨⟨pos,perm,le_rfl,?_,le_rfl⟩,perm,Real.le_sqrt_of_sq_le larg⟩
  have : 4 * (2*b+1 : ℝ) < (p.val : ℝ)^D := by nlinarith
  exact_mod_cast this

lemma eventually_deal (l : S.Scope p) :
    ∀ᶠ D : ℕ in atTop, l.perm ^ D = 1 →
      ∃ b ℓ, Deal l D b ℓ ∧ l.MeterSize b D ∧ 2 ≤ b := by
  filter_upwards [eventually_deal_size l] with D h perm
  exact ⟨_, _, (h perm).1, (h perm).2, by omega⟩

lemma exists_deal_multiple (l : S.Scope p) (n N : ℕ) (hn : 0 < n) :
    ∃ D ≥ N, n ∣ D ∧ ∃ b ℓ, Deal l D b ℓ ∧ l.MeterSize b D ∧ 2 ≤ b := by
  obtain ⟨k,hk⟩ := eventually_atTop.1 ((eventually_ge_atTop N).and (eventually_deal l))
  have hp := orderOf_pos l.perm
  obtain ⟨ge,h⟩ := hk (orderOf l.perm * (n * k))
    ((Nat.le_mul_of_pos_left k hn).trans (Nat.le_mul_of_pos_left _ hp))
  exact ⟨_,ge, dvd_mul_of_dvd_right (dvd_mul_right _ _) _,
    h (by rw [pow_mul,pow_orderOf_eq_one,one_pow])⟩

lemma exists_deal (l : S.Scope p) :
    ∃ D b ℓ, Deal l D b ℓ ∧ l.MeterSize b D ∧ 2 ≤ b :=
  let ⟨D,_,_,h⟩ := exists_deal_multiple l 1 0 Nat.one_pos
  ⟨D,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Crochet
