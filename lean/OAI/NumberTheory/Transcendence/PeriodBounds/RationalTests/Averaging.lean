module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
Two explicit calculations appearing in *Arithmetic estimates* §A.9.
Also for the averaging identity see for affine disks:
`PadicSchanuel.LocalWeights.Polydisc`, from which we adapt.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.After

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice
open scoped Classical Matrix Kronecker

variable {K : Type} [Field K]
variable {I X Y Z : Type}

def rowMap (r : I → K) : Matrix Unit I K :=
  Matrix.of fun _ i => r i

/-- Fold the tagged blocks at one site. -/
def pour (X : Type) (r : I → K) : Matrix X (I × X) K :=
  (rowMap r ⊗ₖ (1 : Matrix X X K)).submatrix (fun j => ((), j)) id

section Pour

variable {S : Type} [Fintype S]

/-- Each piece indexed by i occupies its own block (for nonempty S). -/
def heap [Fintype I] (A : S → Type)
    (x : I → (∀ s, A s) → K) : (∀ s, I × A s) → K :=
  ∑ i, (fun j => if ∀ s, (j s).1 = i then x i (fun s => (j s).2) else 0)

/-- The product of local pours, one per site. -/
def spill (A : S → Type) (r : I → K) :
    Matrix (∀ s, A s) (∀ s, I × A s) K :=
  Matrix.of fun j k => ∏ s, pour (A s) r (j s) (k s)

/-- Bound with equality in the positive-dimensional case. -/
def Fine [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K] [Fintype X] [Fintype Y] (M : Matrix X Y K) : Prop :=
  OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm M ≤ 1 ∧ (Nonempty X → Nonempty Y → OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.matrixMaxNorm M = 1)

end Pour

open scoped Matrix.Norms.L2Operator

class CarryBound : Prop where
  applyHeap {K S I : Type} [Field K] [Fintype S] [Fintype I]
      (A : S → Type) [∀ s, Fintype (A s)] (r : I → K)
      (x : I → (∀ s, A s) → K) :
    spill A r *ᵥ heap A x = ∑ i, (r i ^ Fintype.card S) • x i
  finite {K S I : Type} [Field K] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue K] [Fintype S] [Fintype I]
      (A : S → Type) [∀ s, Fintype (A s)] :
    let r : I → K := fun _ => 1
    Fine (spill A r) ∧ ∀ s, Fine (pour (A s) r)
  arch {S I : Type} [Fintype S] [Fintype I]
      (A : S → Type) [∀ s, Fintype (A s)] (r : I → ℂ) (hr : (∑ i, ‖r i‖^2) ≤ 1) :
    ‖spill A r‖ ≤ 1 ∧ ∀ s, ‖pour (A s) r‖ ≤ 1

class Averaging : Prop where
  average {X : Type} (d n m : ℕ) (hm : d*n < m)
      [Fintype (rootsOfUnity m ℂ)]
      (f : ℂ → X → ℂ)
      (hf : ∀ i, ∃ p : Polynomial ℂ, p.natDegree ≤ d ∧ ∀ z, p.eval z = f z i) :
    Fintype.card (rootsOfUnity m ℂ) = m ∧
      (m : ℂ) • tpow (f 0) n = ∑ z : rootsOfUnity m ℂ, tpow (f z.val) n

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.After
