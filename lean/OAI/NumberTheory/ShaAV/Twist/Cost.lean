module

public import OAI.NumberTheory.ShaFiniteness.Pad.API
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# Cost of a controlled extension

If the relative degree is polynomial in `m` and new ramification occurs only
over fixed primes or primes dividing `m`, the logarithmic root discriminant
grows by O((1 + log m)²), without assuming normality.
-/

public section
noncomputable section
namespace SAV

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness Module Real

attribute [local instance] pads

private theorem primes_small {m : ℕ} (hm : 0 < m) :
    ∃ s : Finset Nat.Primes, (∀ p : Nat.Primes, p ∈ s ↔ p.val ∣ m) ∧ (s.card : ℝ) ≤ 2 * log m := by
  refine ⟨m.primeFactors.subtype Nat.Prime, fun p => ?_, ?_⟩
  · exact Finset.mem_subtype.trans (Nat.mem_primeFactors.trans
      ⟨fun h => h.2.1, fun h => ⟨p.property, h, hm.ne'⟩⟩)
  have h : 2 ^ m.primeFactors.card ≤ m := by
    refine le_trans ?_ (Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m))
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ hp => (Nat.prime_of_mem_primeFactors hp).two_le)
  have h' := log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr h)
  rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at h'
  have hcard : (m.primeFactors.subtype Nat.Prime).card ≤ m.primeFactors.card :=
    Finset.card_le_card_of_injOn Subtype.val
      (fun _ => Finset.mem_subtype.mp) Subtype.val_injective.injOn
  refine (Nat.cast_le.mpr hcard).trans ?_
  nlinarith [one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem rdLog_of_controlled (s : Finset Nat.Primes) (d : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m →
      ∀ F L : Amb, [NumberField F] → [NumberField L] →
      F ≤ L → finrank ℚ L ≤ m^d * finrank ℚ F →
      (∀ p ∉ s, ¬ p.val ∣ m → ∀ e : Pad p, localDiff L e ≤ localDiff F e) →
      rdLog L ≤ rdLog F + C * (1 + log m)^2 := by
  let b := ∏ p ∈ s, p.val
  have hb : 0 < b := Finset.prod_pos fun p _ => p.property.pos
  let a : ℝ := 1 + log b + d
  have hb' := log_nonneg (Nat.one_le_cast.mpr hb)
  have ha : 1 ≤ a := by unfold a; linarith
  refine ⟨2 * a^2, by nlinarith, ?_⟩
  intro m hm F L _ _ hFL hdeg h
  have hm' := log_nonneg (Nat.one_le_cast.mpr hm)
  obtain ⟨t, ht, hc⟩ := primes_small (Nat.mul_pos hb hm)
  have bound : log (↑(b*m)) + d * log m ≤ a * (1 + log m) := by
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
    unfold a
    nlinarith
  refine (Pads.rdLog_le (K := F) t (fun _ => a * (1 + log m)) ?_ ?_).trans ?_
  · intro p hp e
    have hp' := log_le_log (Nat.cast_pos.mpr p.property.pos)
      (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.mul_pos hb hm) ((ht p).mp hp)))
    refine (Pads.localDiff_extension e hFL hdeg).trans ?_
    rw [Nat.cast_pow, log_pow]
    linarith only [bound, hp']
  · intro p hp
    have hp' := (ht p).not.mp hp
    exact h p
      (fun hps => hp' (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hps) m))
      (fun hpm => hp' (dvd_mul_of_dvd_right hpm b))
  · rw [Finset.sum_const, nsmul_eq_mul]
    gcongr 1
    calc
      _ ≤ (2*a*(1+log m)) * (a * (1+log m)) := by gcongr; nlinarith
      _ = _ := by ring

theorem cost_of_controlled (s : Finset Nat.Primes) (d : ℕ) (F : Amb) [NumberField F] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, 0 < m →
      ∀ L : Amb, [NumberField L] →
      F ≤ L → finrank ℚ L ≤ m^d * finrank ℚ F →
      (∀ p ∉ s, ¬ p.val ∣ m → ∀ e : Pad p, localDiff L e ≤ localDiff F e) →
      log (finrank ℚ L) ≤ C * (1 + log m) ∧ adelicCost L ≤ C * (1 + log m)^2 := by
  obtain ⟨C, hC, h⟩ := rdLog_of_controlled s d
  let a := 1 + log (finrank ℚ F) + d
  have hF := log_nonneg (Nat.one_le_cast.mpr (finrank_pos (R := ℚ) (M := F)))
  have ha : 1 ≤ a := by unfold a; linarith
  have ha' : a ≤ 100 * a^2 + |rdLog F| + C := by nlinarith [abs_nonneg (rdLog F)]
  refine ⟨_, ha.trans ha', ?_⟩
  intro m hm L _ hFL hd hu
  have hm' := log_nonneg (Nat.one_le_cast.mpr hm)
  have hd' : 1 + log (finrank ℚ L) ≤ a * (1 + log m) := by
    have hle := log_le_log (Nat.cast_pos.mpr finrank_pos) (Nat.cast_le.mpr hd)
    rw [Nat.cast_mul, Nat.cast_pow, log_mul (by positivity)
      (Nat.cast_pos.mpr finrank_pos).ne', log_pow] at hle
    unfold a
    nlinarith only [hle, hm', hF, Nat.cast_nonneg (α := ℝ) d]
  constructor
  · exact (le_add_of_nonneg_left zero_le_one).trans (hd'.trans (by gcongr))
  · have hL := log_nonneg (Nat.one_le_cast.mpr (finrank_pos (R := ℚ) (M := L)))
    have hrd := (le_abs_self (rdLog F)).trans (le_mul_of_one_le_right (abs_nonneg _)
      (show 1 ≤ (1 + log m)^2 by nlinarith only [hm']))
    unfold adelicCost
    calc
      _ ≤ 100 * (a * (1 + log m))^2 + (|rdLog F| * (1 + log m)^2 + C * (1 + log m)^2) := by
        gcongr
        exact (h m hm F L hFL hd hu).trans (by gcongr)
      _ = _ := by ring

end SAV
