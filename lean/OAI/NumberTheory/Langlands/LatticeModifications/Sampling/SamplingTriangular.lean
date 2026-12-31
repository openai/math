module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Triangular maps
On a closed polydisk: maps with triangular reduction and leading power in each slot.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

noncomputable section

variable {ι K : Type*} [NontriviallyNormedField K]

/-- Closed unit polydisk. -/
def InDisk (x : ι → K) : Prop := ∀ i, ‖x i‖ ≤ 1

/-- A function agreeing with a polynomial on the disk. -/
def PolyDisk (f : (ι → K) → K) : Prop :=
  ∃ g : MvPolynomial ι K, ∀ x, InDisk x → g.eval x = f x

/-- Triangular monic of degree `n` after reduction. -/
structure MonOfPower [LT ι] (n : ℕ) (f : (ι → K) → ι → K) : Prop where
  mem (x) : InDisk x → InDisk (f x)
  same (i x x') : InDisk x → InDisk x' → (∀ j, j < i → ‖x j - x' j‖ < 1) →
    ‖(f x i - x i ^ n) - (f x' i - x' i ^ n)‖ < 1

class TriangularLaw : Prop where
  solve {ι K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [IsAlgClosed K] [Fintype ι] [LinearOrder ι]
    {n : ℕ} (hn : 0 < n) {f : (ι → K) → ι → K} (hf : MonOfPower n f)
    (hp : ∀ i, PolyDisk (f · i)) : ∃ x, InDisk x ∧ f x = 0

end
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
