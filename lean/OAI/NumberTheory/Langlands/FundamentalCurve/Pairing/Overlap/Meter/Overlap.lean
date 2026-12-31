module

public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Hereditary overlap test on a valued lattice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap

open Filter Topology

variable {L M : Type*} [Lattice L] [Lattice M]

/-- Degree valuation. -/
structure Meter (L : Type*) [Lattice L] where
  d : L → ℝ
  mono : Monotone d
  add (x y) : d (x ⊔ y) + d (x ⊓ y) = d x + d y

namespace Meter

variable (m : Meter L)

/-- Height (= increase from the left endpoint to the join). -/
def gain (x y : L) : ℝ := m.d (x ⊔ y) - m.d x

/-- Triangle defect. -/
def gap (A B C : L) := m.gain A C + m.gain B A - m.gain B C

/-- Overlap interval on joins. -/
def touch (A B C : L) := m.d ((A ⊔ B) ⊓ (A ⊔ C)) - m.d A

/-- Increment from new corner of a square. -/
def corner (A B C D : L) := m.gain (A ⊔ B ⊔ C) D

/-- Dual meter turns subobject into quotient argument. -/
def flip : Meter Lᵒᵈ where
  d x := -m.d x
  mono _ _ h := neg_le_neg (m.mono h)
  add x y := by
    change -m.d (_ ⊓ _) + -m.d (_ ⊔ _) = _
    erw [add_comm, ← neg_add, m.add, neg_add]

/-- Dyadic grids. In applications u n is translation by
the (2^n)th power of one unit,
and C n is A translated by that power of the other. -/
structure Grid where
  A : L
  C : ℕ → L
  u : ℕ → L → L
  step (n x) : u (n+1) x = u n (u n x)
  sup (n x y) : u n (x ⊔ y) = u n x ⊔ u n y
  inf (n x y) : u n (x ⊓ y) = u n x ⊓ u n y
  degree (n x) : m.d (u n x) = m.d x
  gain_C (n) : m.gain (C n) (u n (C n)) = m.gain A (u n A)

variable {m}

namespace Grid

variable (g : m.Grid)

/-- Second vertex. -/
abbrev B (n) := g.u n g.A
/-- Fourth vertex. -/
abbrev D (n) := g.u n (g.C n)

/-- Join overlap. -/
abbrev I (n) := m.touch g.A (g.B n) (g.C n)
/-- New-corner increment. -/
abbrev J (n) := m.corner g.A (g.B n) (g.C n) (g.D n)

/-- Asymptotic triangle equality. -/
def Sharp : Prop :=
  Tendsto (fun n => m.gap g.A (g.B n) (g.C n) / 2^n) atTop (𝓝 0)

end Grid
end Meter
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
