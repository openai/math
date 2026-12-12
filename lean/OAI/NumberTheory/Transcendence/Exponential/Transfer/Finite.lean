module

public import OAI.NumberTheory.Transcendence.Exponential.Transfer.Defs
public import Mathlib.NumberTheory.Padics.Complex

/-!
# Transfer through a finite prime
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transfer

open Tensor Tensor.Flat Filter
open scoped Classical

/-- Fixed parameter space. The manuscript works with a chart of this form.
No irreducibility, genericity, or discriminant condition is needed here.
Original coordinates are `coords`, polynomials in a, b, 1/d. -/
structure Chart where
  base : ℕ
  F : Polynomial (MvPolynomial (Fin base) qbar)
  monic : F.Monic
  d : MvPolynomial (Fin base) qbar
  n : ℕ
  coords : Fin n → MvPolynomial (Fin base ⊕ Fin 2) qbar

namespace Chart

variable (C : Chart) {L : Type} [Field L] (σ : qbar →+* L) (a : Fin C.base → L) (b : L)

def fiber : Polynomial L :=
  C.F.map (MvPolynomial.eval₂Hom σ a)

/-- Chart condition. -/
def Point : Prop :=
  (C.fiber σ a).IsRoot b ∧ MvPolynomial.eval₂ σ a C.d ≠ 0

def inputs : Fin C.base ⊕ Fin 2 → L :=
  Sum.elim a ![b, (MvPolynomial.eval₂ σ a C.d)⁻¹]

def values (i : Fin C.n) : L :=
  MvPolynomial.eval₂ σ (C.inputs σ a b) (C.coords i)

def tensor {I : Type} (G : I → MvPolynomial (Fin C.n) qbar) (i : I) : L :=
  MvPolynomial.eval₂ σ (C.values σ a b) (G i)

end Chart

open MeasureTheory

/-- The good-sheet approximation hypothesis for the polynomial family `G`.
Here R,δ are fixed; thus it suffices for instance to have good sets of
relative measure ≥ 1/2 in fixed (up to finitely many choices) polydiscs.
Measure uses ordinary real volume in complex coordinate space. -/
def GoodSheets (C : Chart) (R δ : ℝ) (X : Target) (B g A : ℝ)
    (G : X.Index → MvPolynomial (Fin C.n) qbar) : Prop :=
  ∀ σ : qbar →+* ℂ, ∃ E : Set (Fin C.base → ℂ),
    MeasurableSet E ∧ δ ≤ volume.real E ∧
    ∀ a ∈ E, ‖a‖ ≤ R ∧ MvPolynomial.eval₂ σ a C.d ≠ 0 ∧
    ∀ b, C.Point σ a b →
      ∃ U, Ticket X B (X.cost - g) U ∧ Close A (C.tensor σ a b G) U

def Family (C : Chart) (R δ : ℝ) (X : Target) (B g P Q A : ℝ)
    (G : X.Index → MvPolynomial (Fin C.n) qbar) : Prop :=
  (∀ i, ((G i).totalDegree : ℝ) ≤ P) ∧
  Arith.affineHeight (fun i : X.Index × (Fin C.n →₀ ℕ) => (G i.1).coeff i.2) ≤ Q*B ∧
  GoodSheets C R δ X B g A G

def FiniteSavings (p : ℕ) [Fact p.Prime] (C : Chart) (R δ : ℝ)
    (X : Target) (B g P Q A : ℝ) (T : X.Index → qbar) : Prop :=
  Proportion B⁻¹ fun σ : qbar →+* ℂ_[p] =>
    ∃ G, Family C R δ X B g P Q A G ∧
    ∃ a b, C.Point σ a b ∧ Close Q (σ ∘ T) (C.tensor σ a b G)

/-- EP `thm:A3` (transfer through a finite prime).
It suffices to have the good-sheet hypothesis for the indicated
accuracy, hence in particular arbitrarily large fixed exponents
as in the manuscript imply the contradiction.
The polynomial bounds share an arbitrary common exponent D. -/
def FinitePrime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Chart) (R δ : ℝ), 0 < δ →
  ∀ (J P g Q : ℕ → ℝ) (D : ℕ),
    Tendsto J atTop atTop → SuperPoly J P → Tendsto g atTop (nhds 0) →
    SuperPoly J (fun n => Q n / P n) →
    ∀ᶠ n in atTop,
      let B := J n ^ D
      let A := Q n * J n ^ (10^4 * (D + 1))
      B⁻¹ ≤ g n →
      ∀ (X : Target), Format X B →
      ∀ (T : X.Index → qbar), Arith.affineHeight T ≤ P n * B →
      Direct X (P n) T →
      FiniteSavings p C R δ X B (g n) (P n) (Q n) A T → False

end OAI.NumberTheory.Transcendence.Exponential.Transfer
