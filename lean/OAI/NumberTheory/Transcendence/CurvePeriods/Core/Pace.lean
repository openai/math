module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Pace of asymptotics in the Sharp proof

Parameters from §i7 'Scales and order of limits' of Paper 6. The asymptotics
are for `L` tending to infinity, then along the `fast L` filter of compatible
data, called Paces. This just takes sample scales increasing sufficiently
fast (but not according to any particular formula), and requires divisibility
to avoid rounding lengths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

namespace Pace
def m (L : ℕ) : ℕ := 2 ^ L
def r (L : ℕ) : ℕ := L ^ 5
def H (L : ℕ) : ℕ := (m L)^2 * L^2
def R (L : ℕ) : ℕ := L ^ 20
def depth (L : ℕ) : ℕ := L ^ 8
def lam (L : ℕ) : ℝ := ((2 : ℝ) ^ (L ^ 2))⁻¹
/-- bend = γ -/
def bend (L : ℕ) : ℝ := R L / (H L : ℝ)
/-- Offset budget (padding by ≤1 bit vs manuscript) -/
def K (L s : ℕ) : ℕ := 2 ^ (3 * m L * L^2 / r L + 1 + s * (L * R L))

abbrev Lane (L : ℕ) := Fin (r L)
abbrev Samples (L : ℕ) := Fin (m L)
abbrev Vars (L : ℕ) := Lane L × Samples L
end Pace

open Pace

structure Pace (L : ℕ) where
  T : ℕ
  N : ℕ
  w : Samples L → ℕ
  D : Samples L → ℕ
  T_pos : 0 < T
  N_eq : ∀ i, w i * D i = N
  w_lb : ∀ i, T^10 ≤ w i
  D_lb : ∀ i, T^10 ≤ D i
  sep : ∀ {i j}, i < j → T * w i ≤ w j
  div : ∀ {d : ℕ}, d ≠ 0 → d ≤ T → ∀ i, d ∣ D i

namespace Pace
open Filter

def fast (L : ℕ) : Filter (Pace L) := comap T atTop

theorem tendsto_T (L : ℕ) : Tendsto T (fast L) atTop :=
  tendsto_comap

variable {L : ℕ} (p : Pace L)

/-- Handy fixed o(N) budget much larger than the clock lengths. -/
def light : ℝ := p.N / (p.T : ℝ)

theorem w_pos (i : Samples L) : 0 < p.w i :=
  (pow_pos p.T_pos _).trans_le (p.w_lb i)

theorem D_pos (i : Samples L) : 0 < p.D i :=
  (pow_pos p.T_pos _).trans_le (p.D_lb i)

theorem m_pos (L : ℕ) : 0 < m L :=
  pow_pos (by decide : 0 < (2 : ℕ)) _

instance : NeZero (m L) := ⟨(m_pos L).ne'⟩

theorem N_lb : p.T^20 ≤ p.N := by
  rw [show 20 = 10+10 from rfl, pow_add]
  exact (Nat.mul_le_mul (p.w_lb 0) (p.D_lb 0)).trans_eq (p.N_eq 0)

theorem N_pos : 0 < p.N :=
  (pow_pos p.T_pos _).trans_le p.N_lb

end Pace

end OAI.NumberTheory.Transcendence.CurvePeriods
