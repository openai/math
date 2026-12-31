module

public import OAI.NumberTheory.Langlands.EN.EntropyGeo
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Negative tests for sparse detectors

Paper 4 (`rates:negative`, `rates:sparse`).

We express negative tests on paths at short times, via ordinary polarization
against a test state on some scratch extension (i.e. after tensoring with
a spare register). This polarization divided by time plays the role of a four-point
scalar product. On a chord it limits to the tangent pairing.

Every quantity is charged in energy units with factor `r`, typically `r=M²c`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open EN Filter
open scoped Topology

variable {K : LabelKit} {G : Geo K} {A : Lab K} {I : Type*}

/-- Test state, allowed to use a scratch register (with specified base point). -/
structure Thorn (G : Geo K) (A : Lab K) where
  extra : Lab K
  base : State G extra
  test : State G (A.prod extra)

namespace Thorn

def energy (z : Thorn G A) (o : State G A) : ℝ :=
  dist (o ⊗ₑ z.base) z.test ^ 2

/-- Polarization. -/
def pulse (z : Thorn G A) (o x : State G A) : ℝ :=
  (dist o x ^ 2 + z.energy o - z.energy x)/2

end Thorn

/-- One simultaneous negative test, against all other members.
Test with `h = 1` (fold duration into the budget if needed).
`γ` is the gap and `C` the additive allowance over `E`. -/
def NegativeTest (r E C γ : ℝ) (o : State G A) (y : I → ℝ → State G A) (i : I) : Prop :=
  ∃ (z : Thorn G A) (b : ℝ),
    b ≤ -E + C ∧ r * z.energy o ≤ E + C ∧
    (∀ᶠ t in 𝓝[>] (0 : ℝ), r * z.pulse o (y i t) ≤ t * b) ∧
    ∀ j, j ≠ i → ∀ᶠ t in 𝓝[>] (0 : ℝ), t * (b + γ) ≤ r * z.pulse o (y j t)

/-- Sparse hypothesis with slack and exceptional pair. For high masks
all members may be ordinary; for a singleton none need be ordinary. Assuming additionally
the upper variance bound `E + m`, the exponential rank defect bound applies
to cuts at threshold as low as `E - m`. -/
def Negative (r E m : ℝ) (o : State G A) (y : I → ℝ → State G A) : Prop :=
  ∃ (C γ : ℝ) (ok : I → Prop), 0 < γ ∧ γ ≤ C ∧ m*C ≤ γ^2 / 2000 ∧
    (∀ i j k, i ≠ j → i ≠ k → j ≠ k → ok i ∨ ok j ∨ ok k) ∧
    (∀ i, ok i → NegativeTest r E C γ o y i) ∧
    ∀ i j, ¬ ok i → ¬ ok j → i ≠ j → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t^2 * γ ≤ r * dist (y i t) (y j t)^2

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
