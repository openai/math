module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Tensor.Flat.Defs
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs

/-!
# Prices, formats, sizes and scales for arithmetic transfer
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transfer

open Tensor Tensor.Flat Filter
open scoped Classical

/-- A ticket, dropping the assignment and degree bounds;
`B` budgets the integer coefficients in bits. -/
def Ticket (X : Target) (B p : ℝ) (V : X.Index → ℂ) : Prop :=
  ∃ (σ : Type) (Φ : X.Index → MvPolynomial σ ℤ),
    (∀ i, ∑ d ∈ (Φ i).support, |(((Φ i).coeff d : ℤ) : ℝ)| ≤ (2:ℝ) ^ B) ∧
    (∀ z : σ → ℂ, FTP X.layout
      (fun i => MvPolynomial.eval₂ (Int.castRingHom ℂ) z (Φ i)) p) ∧
    ∃ z, V = fun i => MvPolynomial.eval₂ (Int.castRingHom ℂ) z (Φ i)

/-- Accuracy in bits (using the weaker sup entry norm also at infinity). -/
def Close {ι K : Type} [NormedAddCommGroup K] (P : ℝ) (U V : ι → K) : Prop :=
  ∀ i, ‖U i - V i‖ ≤ (2:ℝ) ^ (-P)

/-- Lower bound on the proportion of embeddings.
Use the degree-unweighted *count* of embeddings of any number field:
above a place this counts that place with multiplicity the local degree.
To make sense for the algebraic closure: cylinders. -/
def Proportion {L : Type} [Field L] (ρ : ℝ) (p : (qbar →+* L) → Prop) : Prop :=
  ∃ (K : IntermediateField ℚ qbar) (_ : NumberField K) (S : Finset (K →+* L)),
    ρ * Nat.card (K →+* L) ≤ S.card ∧
    ∀ φ : qbar →+* L, φ.comp K.val.toRingHom ∈ S → p φ

/-- Budget for log format size (bits). We dropped one side on width. -/
def Format (X : Target) (B : ℝ) : Prop :=
  width X.support ≤ 3 ∧ bits X.Index ≤ B

/-- P eventually dominates every fixed polynomial in J. -/
def SuperPoly (J P : ℕ → ℝ) : Prop :=
  ∀ d : ℕ, ∀ᶠ n in atTop, J n ^ d ≤ P n

/-- Direct (non-congruence) reference accuracy at some embedding. -/
def Direct (X : Target) (P : ℝ) (T : X.Index → qbar) : Prop :=
  ∃ ι : qbar →+* ℂ, Close (P ^ (1/5:ℝ)) (ι ∘ T) (fun i => X.Y i)

end OAI.NumberTheory.Transcendence.Exponential.Transfer
