module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Gear

/-!
# Escape size parameters
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Escape Bands Scope

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F) {p : Nat.Primes}

def digits : ℕ := 8 * S.spanCost
def rounds : ℕ := S.spanCost ^ 6
def swing : ℝ := 512 * S.rounds

lemma span_bound : 512 ≤ S.spanCost := by unfold spanCost; omega
lemma legs_span : Fintype.card S.Leg ≤ S.spanCost := by unfold spanCost; omega
lemma span_ge : 1 ≤ S.spanCost := le_trans (by decide) S.span_bound

lemma digits_bound : 4*S.spanCost < S.digits := by
  have := S.span_ge
  unfold digits
  omega

lemma rounds_ge : 1 ≤ S.rounds := one_le_pow₀ S.span_ge

lemma rounds_pos : 0 < (S.rounds : ℝ) := by exact_mod_cast S.rounds_ge

lemma swing_ge : 512 ≤ S.swing :=
  le_mul_of_one_le_right (by norm_num) (by exact_mod_cast S.rounds_ge)

lemma swing_pos : 0 < S.swing := lt_of_lt_of_le (by norm_num) S.swing_ge

lemma cog_rounds (i) : S.digits * Nat.card (Cog S i) ≤ S.rounds := by
  have : Nat.card (Cog S i) ≤ S.spanCost ^ 3 := by
    unfold Cog
    rw [Nat.card_prod,Nat.card_eq_fintype_card,pow_succ]
    gcongr
    · refine le_trans card_root (Nat.pow_le_pow_left ?_ _)
      unfold spanCost; omega
    · unfold spanCost; omega
  unfold digits rounds
  calc
    _ ≤ S.spanCost * S.spanCost * S.spanCost ^ 3 := by
        gcongr
        exact le_trans (by decide) S.span_bound
    _ = S.spanCost ^ 5 := by ring
    _ ≤ _ := Nat.pow_le_pow_right S.span_ge (by decide)

variable {S} (hs : S.Strong p)
include hs

lemma Strong.half : 2 * (Nat.card S.Emb + 1) ≤ p.val := by
  refine le_trans ?_ hs.le
  refine le_trans ?_ (Nat.pow_le_pow_right S.span_ge (by decide : 2 ≤ 64))
  rw [sq]
  unfold spanCost
  exact Nat.mul_le_mul (by omega) (by omega)

lemma Strong.swing_sq : 512 * S.swing ^ 2 ≤ p.val := by
  rw [swing]
  have : 512 * (512 * S.rounds) ^ 2 ≤ p.val := by
    unfold rounds
    calc
      _ ≤ S.spanCost * (S.spanCost * S.spanCost ^ 6)^2 := by
          gcongr <;> exact S.span_bound
      _ = S.spanCost ^ 15 := by ring
      _ ≤ _ := (Nat.pow_le_pow_right S.span_ge (by decide : 15 ≤ 64)).trans hs.le
  exact_mod_cast this

lemma Strong.swing_lin : 512 * S.swing ≤ p.val := by
  refine le_trans ?_ hs.swing_sq
  gcongr
  exact le_self_pow₀ ((show (1:ℝ) ≤ 512 by norm_num).trans S.swing_ge) (by decide)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
