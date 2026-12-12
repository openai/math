module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.CAngle

/-!
# Angle on single determinant
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

namespace LLC

open Nat (Primes)
variable {n : ℕ} [NeZero n] {q : Primes}

lemma angle_single_inv_of_det (h : ¬ q.val ∣ n) {x : GLq q}
    (hx : x.det = GLq.πq q) :
    (angle n (GLAd.single q x))⁻¹.val = q := by
  rw [← map_inv, val_angle, map_inv, map_inv, GLAd.det_single, hx]
  exact Ifd.mod_unit_prime_inv h

lemma angle_single_eq_one (h : q.val ≡ 1 [MOD n]) {x : GLq q}
    (hx : x.det = GLq.πq q) :
    angle n (GLAd.single q x) = 1 := by
  have hq : ¬ q.val ∣ n := fun hd => q.prop.not_dvd_one ((h.dvd_iff hd).mp dvd_rfl)
  rw [← inv_eq_one]
  apply Units.ext
  rw [angle_single_inv_of_det hq hx,
    (ZMod.natCast_eq_natCast_iff ..).mpr h, Nat.cast_one, Units.val_one]

end LLC
end OAI.NumberTheory.Transcendence.Modularity
