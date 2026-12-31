module

public import OAI.NumberTheory.Langlands.PNT.Primes

/-! Trivial counting estimates. -/

public section
namespace OAI.NumberTheory.Langlands.PNT
open Real Finset

lemma card_primes_le (s : Finset Nat.Primes) {X : ℝ} (hX : 0 ≤ X)
    (h : ∀ p ∈ s, ((p : ℕ) : ℝ) ≤ X) :
    (s.card : ℝ) ≤ X := by
  have hc : s.card ≤ ⌊X⌋₊ := by
    have hm : Set.MapsTo (fun p : Nat.Primes => (p : ℕ)) s (Ioc 0 ⌊X⌋₊ : Finset ℕ) :=
      fun p hp => mem_Ioc.mpr ⟨p.property.pos, Nat.le_floor (h p hp)⟩
    simpa using card_le_card_of_injOn _ hm Subtype.val_injective.injOn
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hX)

lemma card_primes_through {X : ℝ} (hX : 0 ≤ X) :
    ((primes.through X).card : ℝ) ≤ X :=
  card_primes_le _ hX (fun _ hp => primes.mem_through.mp hp)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma norm_theta_le {ι : Type} {S : Size ι} {w : ι → E} {X C R : ℝ}
    (hX : 1 ≤ X) (hR : 0 ≤ R)
    (hc : ((S.through X).card : ℝ) ≤ C)
    (hw : ∀ i ∈ S.through X, ‖w i‖ ≤ R) :
    ‖S.theta w X‖ ≤ C * (log X * R) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hc (mul_nonneg (log_nonneg hX) hR))
  rw [← nsmul_eq_mul, ← sum_const]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (S.L_pos _)]
  have hL : S.L i ≤ log X := Real.log_le_log (S.pos i) (S.mem_through.mp hi)
  exact mul_le_mul hL (hw i hi) (norm_nonneg _) (log_nonneg hX)

lemma norm_theta_primes_le {w : Nat.Primes → E}
    (hw : ∀ p, ‖w p‖ ≤ 1) {X : ℝ} (hX : 1 ≤ X) :
    ‖primes.theta w X‖ ≤ X * log X := by
  simpa using (norm_theta_le hX zero_le_one (card_primes_through (zero_le_one.trans hX))
    (fun p _ => hw p))

end OAI.NumberTheory.Langlands.PNT
