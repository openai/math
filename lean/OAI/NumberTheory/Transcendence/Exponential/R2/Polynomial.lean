module

public import OAI.NumberTheory.Transcendence.Exponential.R2.Spec
public import Mathlib.Algebra.MvPolynomial.Eval

/-! # Polynomial tests in EP

Any polynomial relation (algebraic coefficients) among comparison-matrix
entries is tested by a row on an EP expression (finite direct sum of tensor
products of letters). As a formula, even after substituting other matrices
(for the invertible comparisons).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.R2

open Matrix Groups

namespace PolynomialTester

variable (K : IntermediateField ℚ ℂ) (S : Set Nat.Primes)

abbrev System (m : FI) := RSys qbar (↥S × ↥(GK K)) m

variable {ι : Type} (n : ι → FI)

abbrev Family := ∀ i, System K S (n i)

/-- Finite tensor product from the family. -/
inductive Tensor : (m : FI) → (Family K S n → System K S m) → Prop where
  | var (i : ι) : Tensor (n i) (fun X => X i)
  | unit : Tensor (.of Unit) (fun _ => RSys.unit _ _)
  | tens {m m' f g} : Tensor m f → Tensor m' g →
      Tensor (.of (m × m')) (fun X => (f X).tens (g X))

/-- Nonempty finite direct sum of tensor products. -/
inductive Formula : (m : FI) → (Family K S n → System K S m) → Prop where
  | single {m f} : Tensor K S n m f → Formula m f
  | sum {m m' f g} : Formula m f → Formula m' g →
      Formula (.of (m ⊕ m')) (fun X => (f X).sum (g X))

abbrev Coord := (i : ι) × ((n i) × (n i))

end PolynomialTester

open PolynomialTester

def PolynomialTester : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (S : Set Nat.Primes)
    (ι : Type) (n : ι → FI) (p : MvPolynomial (Coord n) qbar),
    ∃ (m : FI) (f : Family K S n → System K S m) (α : m → qbar) (v : m → ℤ),
      Formula K S n m f ∧ ∀ X,
        test (f X) α 1 ⬝ᵥ (fun i => (v i : ℂ)) =
          MvPolynomial.aeval (fun i => (X i.1).P i.2.1 i.2.2) p ∧
        ((∀ i, Expression (X i)) →
          Expression (f X) ∧ Qualitative (f X) ∧ Quantitative (f X))

end OAI.NumberTheory.Transcendence.Exponential.R2
