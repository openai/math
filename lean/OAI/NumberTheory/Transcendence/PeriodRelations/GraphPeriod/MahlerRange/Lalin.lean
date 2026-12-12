module

public import OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerMeasure

/-!
# Lalín family, and ranges of Mahler measure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange

/-- Ordinary polynomial with integer coefficients (presented as Laurent
polynomial over the algebraic numbers). -/
def Ordinary {n : ℕ} (p : LPoly qbar n) : Prop :=
  (∀ e ∈ p.coeff.support, 0 ≤ e) ∧ (∀ e, ∃ m : ℤ, p.coeff e = (m : qbar))

/-- Multiplicative measures of nonzero ordinary integer polynomials in
at most d variables. -/
def measures (d : ℕ) : Set ℝ :=
  {x | ∃ n ≤ d, ∃ p : LPoly qbar n,
    Ordinary p ∧ p ≠ 0 ∧ x = Real.exp (malog p)}

def var {n : ℕ} (i : Fin n) : LPoly qbar n :=
  AddMonoidAlgebra.single (Pi.single i 1) 1

/-- The family Q_j, for j ≥ 2. Variable 0 is z. -/
def lalin : (j : ℕ) → LPoly qbar j
  | 0 => 1
  | n+1 => (∏ i : Fin n, (1 + var i.succ)) + var 0 * ∏ i : Fin n, (1 - var i.succ)

end OAI.NumberTheory.Transcendence.PeriodRelations.GraphPeriod.MahlerRange
