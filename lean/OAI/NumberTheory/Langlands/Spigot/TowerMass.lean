module

public import OAI.NumberTheory.Langlands.Spigot
import Mathlib.Tactic.Linarith

/-!
# Mass through the peeling tower
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Spigot

/-- Sum of powers up to n, the rank cost to peel n levels. -/
def mass (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 1 + mass x n * x

theorem mass_mono {x : ℝ} (hx : 0 ≤ x) : Monotone (mass x) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => simp only [mass]; linarith
  | succ n ih =>
    exact add_le_add_right (mul_le_mul_of_nonneg_right ih hx) 1

theorem one_le_mass {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 1 ≤ mass x n :=
  mass_mono hx (Nat.zero_le n)

theorem mass_pos {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 < mass x n :=
  lt_of_lt_of_le one_pos (one_le_mass hx _)

theorem Tower.rank {N : Ac} [Tensor N] {r : N → ℝ} (hr : IsRank r)
    {Y : N} {n} {root top : Spigot Y} {p} (t : Tower root n top p) :
    r top.carrier = r root.carrier * mass (r Y) n := by
  induction t with
  | leaf => rw [mass, mul_one]
  | fork _ s _ _ ih =>
    rw [hr.iso s.iso, hr.bip, hr.tensor, ih, mass, mul_add, mul_one, mul_assoc]

end OAI.NumberTheory.Langlands.Spigot
