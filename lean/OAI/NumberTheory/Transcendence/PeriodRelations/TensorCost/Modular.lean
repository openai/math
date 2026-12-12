module

public import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.Basic

/-!
# Form of the modular price inequality, prop:T-modular of Paper 7
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost

open Tensor Tensor.Flat
open scoped Classical

variable {X : Type} [Fintype X]

def loss (p : ℝ) := -p * Real.logb 2 p

structure Modular (L : Layout Plane X) (S : Finset Plane) (Y : X → ℂ) (w : ℝ) : Prop where
  inequality (Z E G : X → ℂ) (b q : ℕ) (hq : 1 ≤ q)
    (hsum : Y = Z + E + G)
    (hz : ∀ i, ∃ m : ℤ, Z i = (m : ℂ) / 2 ^ b)
    (hg : ∀ i, ∃ m : ℤ, G i = 2 ^ q * (m : ℂ)) :
    let α := Real.logb 2 (1 + 3 * (fro E / fro Y))
    let β := (b : ℝ) / (q + b)
    let θ := 1 - α - β
    0 < θ → Z ≠ 0 ∧
    ∀ z e g : ℝ, FTP L Z z → FTP L E e → FTP L G g →
      θ * (w - z) ≤ α * max 0 (e - w) + β * max 0 (g - w) +
        Δ S * (loss θ + loss α + loss β)
  mod_two (Z : X → ℂ) (hz : ∀ i, ∃ m : ℤ, Y i - Z i = 2 * (m : ℂ))
    (c : ℝ) (hc : FTP L Z c) : w ≤ c

end OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost
