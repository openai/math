module

public import OAI.NumberTheory.ShaFiniteness.Twist.Approx

/-!
Elementary size facts
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.ShaFiniteness
namespace Seed

lemma good_not_dvd_D {E : Geo} {p : Nat.Primes} (hp : E.Good p) (u : Param) :
    ¬ p.val ∣ u.D := by
  rw [u.D_dyadic]
  exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) ((by decide : 2 < 5).trans_le hp.1)
    (p.property.dvd_of_dvd_pow h)

lemma log_finrank_nonneg (K : Amb) [NumberField K] :
    0 ≤ log (finrank ℚ K) :=
  log_nonneg (Nat.one_le_cast.mpr finrank_pos)

lemma log_finrank_map (K : Amb) (g : ℂ →ₐ[ℚ] ℂ) :
    log (finrank ℚ (K.map g)) = log (finrank ℚ K) := by
  rw [(K.equivMap g).toLinearEquiv.finrank_eq]

lemma log_finrank_sup (K L : Amb) [NumberField K] [NumberField L] :
    log (finrank ℚ ↥(K ⊔ L)) ≤ log (finrank ℚ K) + log (finrank ℚ L) := by
  rw [← log_mul (Nat.cast_pos.mpr finrank_pos).ne' (Nat.cast_pos.mpr finrank_pos).ne',
    ← Nat.cast_mul]
  exact log_le_log (Nat.cast_pos.mpr finrank_pos)
    (Nat.cast_le.mpr (K.finrank_sup_le L))

end Seed
end OAI.NumberTheory.ShaFiniteness
