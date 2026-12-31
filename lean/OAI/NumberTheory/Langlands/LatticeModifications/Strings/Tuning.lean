module

public import Mathlib.Data.PNat.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Vacuum.Oracle

/-!
# Fees with variable-width and variable-arity grains

Shelf-ray API, analogous to `Supply.Vacuum.Shelf.Fee`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Strings

open Supply Vacuum Dust

/-- Grain recipe parameters as functions on grain names. -/
structure Tuning where
  arity : Badges → ℕ+
  width : Badges → ℝ

namespace Tuning
variable (t : Tuning)

/-- Effective subtraction of one grain. -/
def cost (Y : Badges) : ℝ := t.width Y / t.arity Y

/-- Total subtraction. -/
def debt (G : Finset Badges) : ℝ := ∑ y ∈ G, t.cost y

end Tuning

structure Fee (S : Shelf) (s : ℕ) (L : Face) (d : Cell Badge) (a : ℝ) (t : Tuning) : Prop where
  base : S.Unary s d.A
  slots : L.slots = {s}
  width_base : width d.A = ray L a
  grains : d.G.Nonempty
  each : ∀ Y ∈ d.G, S.Unary s Y
  width_grains : ∀ Y ∈ d.G, width Y = ray L (t.width Y)
  lags : ∀ Y ∈ d.G, S.Lags Y d.A
  disj : ∀ Y ∈ d.G, Disjoint d.A Y
  pairs : (d.G : Set Badges).Pairwise Disjoint
  grain_pos : ∀ Y ∈ d.G, 0 < t.width Y
  surplus : t.debt d.G < a

end OAI.NumberTheory.Langlands.LatticeModifications.Strings
