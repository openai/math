module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.VDisc

/-!
# Tate twists of polarized filtrations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec

open Matrix

variable {n : Type} [DecidableEq n] [Fintype n]

namespace Pairing

variable (B : Pairing n)

/-- Pairing for Tate-twisted flags. -/
def twist (k : ℤ) : Pairing n where
  Q := ((-1 : ℝ) ^ k) • B.Q
  herm := B.herm.smul (by exact (star_trivial _))
  isUnit := by
    let u : ℝˣ := Units.mk0 _ (zpow_ne_zero k (neg_ne_zero.mpr one_ne_zero))
    exact B.isUnit.smul u
  L := B.L + k.natAbs

lemma twist_h (k : ℤ) (u v : n → ℂ) :
    (B.twist k).h u v = ((-1 : ℝ) ^ k) • B.h u v := by
  change star u ⬝ᵥ (_ • B.Q) *ᵥ v = _
  rw [smul_mulVec, dotProduct_smul]
  rfl

lemma twist_h_zero (k : ℤ) (u v : n → ℂ) :
    (B.twist k).h u v = 0 ↔ B.h u v = 0 := by
  rw [twist_h, smul_eq_zero, or_iff_right (by exact zpow_ne_zero k (by simp))]

variable {B} {g N : Mat n} {F : Filtration n} {w : ℤ}

lemma Isom.twist (h : B.Isom g) (k : ℤ) : (B.twist k).Isom g := by
  change _ * (_ • B.Q) * _ = _
  rw [mul_smul_comm, smul_mul_assoc, h]
  rfl

lemma Skew.twist (h : B.Skew N) (k : ℤ) : (B.twist k).Skew N := by
  change _ * (_ • B.Q) + (_ • B.Q) * _ = 0
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, h, smul_zero]

lemma Positive.twist (h : B.Positive F) (k : ℤ) :
    (B.twist k).Positive (fun p => F (p + k)) where
  anti _ _ le := h.anti (by omega)
  top := top_unique (h.top.ge.trans (h.anti (by
    change -((B.L + k.natAbs : ℕ) : ℤ) + k ≤ -(B.L : ℤ); omega)))
  bot := bot_unique ((h.anti (by
    change (B.L : ℤ) + 1 ≤ ((B.L + k.natAbs : ℕ) : ℤ) + 1 + k; omega)).trans h.bot.le)
  pos p v hv hne ho := by
    change 0 < _ * ((B.twist k).h v v).re
    rw [twist_h, Complex.smul_re, smul_eq_mul, ← mul_assoc, ← zpow_add₀ (by simp)]
    apply h.pos _ v hv hne
    intro u hu
    apply (twist_h_zero B k u v).mp
    apply ho
    rwa [show p + 1 + k = p + k + 1 by omega]

end Pairing

omit [DecidableEq n] in
lemma Lowers.twist {N : Mat n} {F : Filtration n} (h : Lowers N F) (k : ℤ) :
    Lowers N (fun p => F (p + k)) := by
  intro p v hv
  dsimp only
  rw [show p - 1 + k = p + k - 1 by omega]
  exact h _ v hv

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
