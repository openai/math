module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Score recurrence and beam data

P8 "Quantitative control at return powers" as a standalone
result.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped ComplexConjugate InnerProductSpace Real

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn


/-- Normalized trace for a multiset of phases including multiplicities. -/
def trace (m : Multiset Circle) (h : ℤ) : ℂ :=
  (m.map fun w : Circle => (w : ℂ) ^ h).sum / m.card

/-- Return phases on the arc centred at `l`, radius `ε`. -/
def OnArc (m : Multiset Circle) (h : ℤ) (l : Circle) (ε : ℝ) : Prop :=
  ∀ w ∈ m, ∃ t : ℝ, |t| ≤ ε ∧ w ^ h = l * Circle.exp t

def poly (m : Multiset Circle) : ℂ[X] :=
  (m.map fun w : Circle => X - C (w : ℂ)).prod

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `P` gives a (two-sided) recurrence on the complex score sequence. -/
def Kills (P : ℂ[X]) (Z : ℤ → V) : Prop :=
  ∀ j : ℤ, ∑ n ∈ P.support, P.coeff n • Z (j + n) = 0

/-- Score hypotheses. The characteristic polynomial suffices. -/
structure Score (m : Multiset Circle) (Z : ℤ → V) : Prop where
  norm_sq (j : ℤ) : ‖Z j‖ ^ 2 = 2
  recurrence : Kills (poly m) Z

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- One-coordinate beam vector with the denominator cleared, `B_i(t e_s)`. -/
def beam (U M : W) (x : ℂ →ₗ[ℝ] W) (t : ℂ) : W :=
  U + √2 • x t + ‖t‖ ^ 2 • M

/-- Pair of pitches represented in a real inner-product space, e.g.
their grid. `z` represents the complexification score
`x(1) - i x(i)`, and similarly `z'`. Here we only need the
cross pairing to be correct. No common space for the `U`s at
*different* pitch pairs is needed. -/
structure Pair (z z' : V) (U U' M : W) (x x' : ℂ →ₗ[ℝ] W) : Prop where
  norm_left : ‖U‖ = 1
  norm_right : ‖U'‖ = 1
  norm_marker : ‖M‖ = 1
  orth_left : ⟪U, M⟫_ℝ = 0
  orth_right : ⟪M, U'⟫_ℝ = 0
  cross_re : (⟪z, z'⟫_ℂ).re = ⟪x 1, x' 1⟫_ℝ + ⟪x .I, x' .I⟫_ℝ
  cross_im : (⟪z, z'⟫_ℂ).im = ⟪x .I, x' 1⟫_ℝ - ⟪x 1, x' .I⟫_ℝ
  nonneg (t u : ℂ) : 0 ≤ ⟪beam U M x t, beam U' M x' u⟫_ℝ

theorem norm_sq_error {z z' : V} (hz : ‖z‖ ^ 2 = 2) (hz' : ‖z'‖ ^ 2 = 2)
    (l : Circle) :
    ‖z' - (l : ℂ) • z‖ ^ 2 = 4 - 2 * (conj (l : ℂ) * ⟪z, z'⟫_ℂ).re := by
  rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ), inner_smul_left,
    norm_smul, Circle.norm_coe, one_mul, hz, hz']
  simp only [RCLike.re_to_complex]
  ring

end OAI.NumberTheory.Langlands.GaloisReciprocity.PacketReturn
