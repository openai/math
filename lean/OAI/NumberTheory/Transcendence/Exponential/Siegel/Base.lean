module

public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Siegel space, theta constants, and rational Lie slices

Conventions: standard skew form Matrix.J; lattice period matrix W τ = [τ I].
Matrix analytic statements in this development use the elementwise norm.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Siegel

open Matrix
open scoped Matrix.Norms.Elementwise

/-- Indices for the (co)homology basis. -/
abbrev Idx (g : ℕ) := Fin g ⊕ Fin g
/-- Ambient space for the genus g Siegel domain. -/
abbrev Mat (g : ℕ) := Matrix (Fin g) (Fin g) ℂ
/-- Matrices on real homology. -/
abbrev EndMat (g : ℕ) := Matrix (Idx g) (Idx g) ℝ

variable {g : ℕ}

def X (τ : Mat g) : Matrix (Fin g) (Fin g) ℝ := τ.map Complex.re
def Y (τ : Mat g) : Matrix (Fin g) (Fin g) ℝ := τ.map Complex.im

/-- Membership in Siegel upper half space. -/
def IsSiegel (τ : Mat g) : Prop := τ.IsSymm ∧ (Y τ).PosDef

/-- Lattice periods, also change of coordinates to Lie from real homology. -/
def W (τ : Mat g) : Matrix (Fin g) (Idx g) ℂ := fromCols τ 1

/-- Complex structure induced by W. -/
def C (τ : Mat g) : EndMat g :=
  fromBlocks ((Y τ)⁻¹ * X τ) (Y τ)⁻¹
    (-Y τ - X τ * (Y τ)⁻¹ * X τ) (-(X τ * (Y τ)⁻¹))

/-- Complex structures compatible with the standard skew form. -/
def Valid (S : EndMat g) : Prop :=
  S * S = -1 ∧ (J (Fin g) ℝ * S).PosDef

/-- Theta term exponential with arbitrary complex vector index. -/
def θexp (τ : Mat g) (z u : Fin g → ℂ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * (u ⬝ᵥ (τ *ᵥ u) + 2 * (u ⬝ᵥ z)))

def θterm (a b : Fin g → ℂ) (τ : Mat g) (z : Fin g → ℂ) (n : Fin g → ℤ) : ℂ :=
  θexp τ (z + b) ((fun i => (n i : ℂ)) + a)

/-- Theta with characteristics (a,b). -/
def θ (a b : Fin g → ℂ) (τ : Mat g) (z : Fin g → ℂ) : ℂ :=
  ∑' n, θterm a b τ z n

/-- Rational theta characteristics. -/
abbrev TChar (g : ℕ) := (Fin g → ℚ) × (Fin g → ℚ)

def θχ (χ : TChar g) (τ : Mat g) (z : Fin g → ℂ) : ℂ :=
  θ (fun i => χ.1 i) (fun i => χ.2 i) τ z

def θ₀ (χ : TChar g) (τ : Mat g) : ℂ := θχ χ τ 0

/-- Arithmeticity condition on theta coordinates of a Siegel point. -/
def IsArithmetic (τ : Mat g) : Prop :=
  ∀ a b : TChar g, θ₀ a τ / θ₀ b τ ∈ qbar

/-- Belongs to the Lie algebra of the symplectic group. -/
def InfSp (A : EndMat g) : Prop := (J (Fin g) ℝ * A).IsSymm

/-- Rational Lie subalgebra of the symplectic algebra. -/
@[ext]
structure Loc (g : ℕ) where
  L : Submodule ℝ (EndMat g)
  bracket_closed : ∀ ⦃A B⦄, A ∈ L → B ∈ L → A * B - B * A ∈ L
  infSp : ∀ ⦃A⦄, A ∈ L → InfSp A
  rational : Submodule.span ℝ
    {x : EndMat g | x ∈ L ∧ ∃ q : Matrix (Idx g) (Idx g) ℚ, x = q.map Rat.cast} = L

/-- The corresponding slice of Siegel space. -/
def loc (D : Loc g) : Set (Mat g) := {τ | IsSiegel τ ∧ C τ ∈ D.L}

end OAI.NumberTheory.Transcendence.Exponential.Siegel
