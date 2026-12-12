module

public import OAI.NumberTheory.Transcendence.Arith.Geometry.Transfer
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Clipping lemma interface

Gaussian rational matrices of bounded common height have partial
inverses whose *common* height is still controlled. The loss on
log-height is inversely proportional to the fractional rank error
(with a correction for log dimension). For the growing-cover
argument of Paper 1.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

open Module (Basis finrank)
open scoped Classical

open Real

universe u v

/-- Clipping lemma (assembly interface). -/
class Clip : Prop where
  inverse {m : Type u} {n : Type v} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix m n ℂ) (H : ℝ) (hA : ∀ i j, ‖A i j‖ ≤ exp H)
    (d : ℕ) (dpos : 0 < d) (hd : d ≤ exp H)
    (ha : ∀ i j, (d : ℂ) * A i j ∈ gaussian)
    (ρ : ℝ) (ρpos : 0 < ρ) (hρ : ρ ≤ 1) :
    let H' := 100 * (H + log (A.rank + 1) + 1) / ρ
    ∃ (B : Matrix n m ℂ) (D : ℕ), (∀ i j, ‖B i j‖ ≤ exp H') ∧
      0 < D ∧ D ≤ exp H' ∧ (∀ i j, (D : ℂ) * B i j ∈ gaussian) ∧
      ↑(A - A * B * A).rank ≤ ρ * A.rank ∧
      ↑(1 - A * B).rank ≤ Fintype.card m - (1 - ρ) * A.rank ∧
      ↑(1 - B * A).rank ≤ Fintype.card n - (1 - ρ) * A.rank

end OAI.NumberTheory.Transcendence.Arith
