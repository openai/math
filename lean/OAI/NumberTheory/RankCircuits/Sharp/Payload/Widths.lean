module

public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Parameters

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]


namespace Stage

variable [NumberField K] (s : Stage K)

def wpre (k : ℕ) := k * log 2 + 10 * s.P
def z (k : ℕ) := k * log 2 + 20 * s.P
def v (k : ℕ) := s.L * (k * log 2) + s.W

lemma z_nonneg (k) : 0 ≤ s.z k := by
  unfold z
  have : 0 ≤ log (2:ℝ) := by linarith [ln2_dn]
  have := s.P0
  positivity

lemma v_exp (k) : exp (s.v k) = (2:ℝ)^(k*s.L) * exp s.W := by
  rw [v, exp_add, ← exp_bits, Nat.cast_mul]
  ring_nf

variable {k : ℕ}

lemma parcel_small (p : Parcel K k) (σ : Arch K) :
    ‖σ p.val‖ ≤ exp (k * log 2 + s.P) := by
  rw [exp_add, exp_bits]
  apply (p.size σ).trans
  gcongr
  linarith [add_one_le_exp s.P, s.highRad, s.HP]

lemma parcel_size (p : Parcel K k) (σ : Arch K) :
    ‖σ p.val‖ ≤ exp (s.z k) :=
  (s.parcel_small p σ).trans (exp_le_exp.mpr (by unfold z; linarith [s.P0]))

lemma parcel_tint (p : Parcel K k) (j : Fin s.L) (σ : Arch K) :
    ‖σ ↑(tint s.ϖ s.m j * p.val)‖ ≤ exp (s.wpre k - 2*s.g) := by
  have h : ‖σ (tint s.ϖ s.m j)‖ ≤ exp s.P := by
    rw [tint]
    split
    · simpa using one_le_exp_iff.mpr s.P0.le
    · linarith [add_one_le_exp s.P, s.highTint σ, s.HP]
  change ‖σ ((tint s.ϖ s.m j : K) * p.val)‖ ≤ _
  rw [map_mul, norm_mul]
  apply (mul_le_mul h (s.parcel_small p σ) (norm_nonneg _) (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp, wpre]
  linarith [s.gP, s.g0]

lemma parcel_noisy {b x : 𝓞 K} {σ : Arch K}
    (hb : ‖σ b‖ ≤ exp (s.wpre k - 2*s.g))
    (hx : ‖σ x‖ ≤ exp (s.wpre k + 2*s.g)) :
    ‖σ ↑(b + x)‖ ≤ exp (s.z k) := by
  have hb' := hb.trans (exp_le_exp.mpr (show _ ≤ s.wpre k + 2*s.g by linarith [s.g0]))
  change ‖σ ((b : K) + x)‖ ≤ _
  rw [map_add]
  apply ((norm_add_le ..).trans (add_le_add hb' hx)).trans
  rw [← two_mul]
  exact soak (by unfold z wpre; linarith [s.gP, s.huge])

lemma room_x (k : ℕ) :
    s.L*s.z k + s.B*s.L*(s.g+log s.L) ≤ s.v k - 9*s.g := by
  have hp : s.L * s.P ≤ s.R := mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (by positivity) s.hA) s.P0.le
  have hb : s.B*(s.g+log s.L) ≤ s.P :=
    mul_le_mul_of_nonneg_right s.highB (by linarith [s.g0, s.log0])
  unfold z v
  linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg s.L),
    s.wide, s.gP, s.PR, s.R0]

end Stage

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
