module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Tempo.Timing
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.CMGeometry
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Information volumes of CM alphabets
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

open Real Tiles

/-- Total information in a finite uniform alphabet (in nats). -/
def bulk (A : Type*) : ℝ := log (Nat.card A)

lemma bulk_nonneg (A : Type*) : 0 ≤ bulk A := by
  rcases Nat.eq_zero_or_pos (Nat.card A) with h | h
  · simp [bulk, h]
  · exact log_nonneg (by exact_mod_cast h)

lemma bulk_prod (A B : Type*) [Finite A] [Nonempty A] [Finite B] [Nonempty B] :
    bulk (A × B) = bulk A + bulk B := by
  unfold bulk
  rw [Nat.card_prod, Nat.cast_mul, log_mul]
  · exact_mod_cast Nat.card_pos (α := A) |>.ne'
  · exact_mod_cast Nat.card_pos (α := B) |>.ne'

lemma bulk_lab (A B : Alphabet) : bulk (A.prod B) = bulk A + bulk B :=
  bulk_prod A B

lemma bulk_tuple (A : Type*) [Finite A] (d : ℕ) : bulk (Fin d → A) = d * bulk A := by
  simp [bulk, Nat.card_fun, log_pow]

lemma bulk_tint (N : ℕ) [NeZero N] : bulk (Tint N) = 2 * log N := by
  simp [bulk, Nat.card_eq_fintype_card, card_tint, log_pow]

lemma bulk_zmod (N : ℕ) [NeZero N] : bulk (ZMod N) = log N := by
  simp [bulk, Nat.card_eq_fintype_card, ZMod.card]

lemma bulk_z (N J : ℕ) [NeZero N] : bulk (Z N J) = J * log N := by
  rw [Z, bulk_tuple, bulk_zmod]

lemma bulk_grid (n : ℕ) [NeZero n] {r : ℕ} (K : YKit r) :
    bulk (K.Y n) = bulk K.Box + r * log n := by
  rw [YKit.Y, bulk_prod, bulk_z]

namespace Tempo

variable {c : Tempo}

lemma Plan.bulk_w (p : c.Plan) : bulk (W p.N c.d p.J) = 2 * c.d * p.width := by
  rw [W, bulk_tuple, bulk_tuple, bulk_tint, Plan.width]
  ring

lemma Plan.bulk_mask (p : c.Plan) :
    bulk (MaskTape p.N c.d p.J) = 2 * c.d * p.width := p.bulk_w

lemma Plan.bulk_circle (p : c.Plan) : bulk (torus p.J p.N) = p.width := bulk_z p.N p.J

private lemma card_est {A : Type*} [Finite A] [Nonempty A] {l : ℝ} {n m : ℕ}
    (h : (Nat.card A : ℝ) ≤ (exp l ^ n) ^ m) : bulk A ≤ n * m * l := by
  have e : (0:ℝ) < Nat.card A := by exact_mod_cast Nat.card_pos
  rw [bulk]
  apply (log_le_log e h).trans
  rw [log_pow, log_pow, log_exp, mul_comm (n:ℝ) (m:ℝ), mul_assoc]

variable {K : YKit c.r}

namespace Big
variable (h : c.Big)
include h

lemma box_cost (hK : K.Good c.L) : bulk K.Box ≤ c.M ^ 32 * c.T := by
  apply (card_est hK.card_box).trans
  tropical unfold [M, L] [h.r, h.stock]

lemma noise_cost (hK : K.Good c.L) : bulk K.Noise ≤ c.M ^ 32 * c.T := by
  apply (card_est hK.card_noise).trans
  tropical unfold [M, L] [h.r, h.stock]

lemma box_k (hK : K.Good c.L) : bulk K.Box ≤ c.k * c.T := by
  tropical [h.box_cost hK, c.cast_k, h.stock]

lemma kT : c.k * c.T ≤ exp c.T := by
  rw [show c.T = c.T/2 + c.T/2 by ring, exp_add, add_halves]
  have b : c.T/2 ≤ exp (c.T/2) :=
    (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  tropical [b, h.stock, c.cast_k]

lemma grid_cost (p : c.Plan) (hK : K.Good c.L) :
    bulk (K.Y p.n) ≤ c.M ^ 2 * exp c.T := by
  rw [bulk_grid]
  tropical unfold [M] [h.r, h.box_k hK, h.kT, h.stock, p.n_T]

variable {p : c.Plan} {P : Pos.Kit p.N c.d p.J}

/-- Noise entropy of W-channel. -/
lemma w_cost (hP : P.Good c.L) (i : Bool) :
    bulk (P.w i).D ≤ c.M ^ 32 * c.T * p.J := by
  apply (card_est (hP.card_w i)).trans
  tropical unfold [M, L] [h.d, h.stock, p.J_one]

lemma z_cost (hP : P.Good c.L) (i : Bool) :
    bulk (P.z i).D ≤ c.M ^ 32 * c.T * p.J := by
  apply (card_est (hP.card_z i)).trans
  tropical unfold [L, M] [h.stock, p.J_one]

lemma bin_cost (p : c.Plan) {A : Type*} [Finite A] [Nonempty A]
    (hA : (Nat.card A : ℝ) ≤ exp c.L ^ 201) :
    bulk (Fin c.d → Fin p.J → A) ≤ c.M ^ 32 * c.T * p.J := by
  rw [bulk_tuple, bulk_tuple]
  tropical unfold [M, L] [h.stock, h.d, p.J_one, card_est (le_trans hA (pow_one _).ge)]

lemma cost_score (p : c.Plan) {x : ℝ} (hx : x ≤ c.M ^ 32 * c.T * p.J) :
    p.u * √x ≤ c.M ^ 16 * p.error := by
  tropical unfold [Plan.error, Plan.u] [hx, p.J_one, p.T_N, h.stock]

end Big
end Tempo
end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
