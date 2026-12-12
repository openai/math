module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.Algebra.Lie.OfAssociative

/-!
# Real matrix groups and flows: basic definitions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Flow

open Matrix Filter Topology
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Subgroup (GL ι ℝ)}

abbrev Mat (ι : Type) := Matrix ι ι ℝ

scoped instance : LieRing (Matrix ι ι ℝ) := LieRing.ofAssociativeRing

/-- Matrix of a group element. -/
def mat (x : G) : Mat ι := x.val.val

/-- Operator size, also controlling inverse. -/
def size (x : G) : ℝ := max ‖mat x‖ ‖mat x⁻¹‖

def Ad (x : G) : Mat ι →ₗ[ℝ] Mat ι := LinearMap.mulLeftRight ℝ (mat x, mat x⁻¹)

def IsRatMat {j k : Type} (X : Matrix j k ℝ) : Prop :=
  ∀ a b, ∃ q : ℚ, ↑q = X a b

def IsIntMat {j k : Type} (X : Matrix j k ℝ) : Prop :=
  ∀ a b, ∃ q : ℤ, ↑q = X a b

def IsIntegralGroup (Γ : Subgroup G) : Prop := ∀ γ ∈ Γ, IsIntMat (mat γ)

def expGL (X : Mat ι) : GL ι ℝ := (Matrix.isUnit_exp X).unit

/-- Connected closed real matrix group with Lie algebra and exponential chart.
`exp_local` specifies local surjectivity. -/
structure Model (G : Subgroup (GL ι ℝ)) where
  L : LieSubalgebra ℝ (Mat ι)
  closed : IsClosed (G : Set (GL ι ℝ))
  connected : ConnectedSpace G
  exp_mem {X : Mat ι} : X ∈ L → expGL X ∈ G
  exp_local : ∀ s ∈ 𝓝 (0 : L),
    ∀ᶠ x : G in 𝓝 1, ∃ X ∈ s, expGL X.val = x.val

namespace Model
variable (p : Model G)

def exp (X : p.L) : G := ⟨_, p.exp_mem X.property⟩

/-- Lie algebra is rational, i.e. spanned by its rational points. -/
def Rational : Prop :=
  Submodule.span ℝ {X | X ∈ p.L ∧ IsRatMat X} = p.L.toSubmodule

abbrev Simple : Prop := LieAlgebra.IsSimple ℝ p.L

def Semisimple : Prop :=
  sSup {I : LieIdeal ℝ p.L | LieAlgebra.IsSimple ℝ I} = ⊤

end Model

/-- A real sl₂-triple. Required full (not contained in a proper ideal). -/
structure Triple (p : Model G) where
  H : Mat ι
  E : Mat ι
  B : Mat ι
  H_mem : H ∈ p.L
  E_mem : E ∈ p.L
  B_mem : B ∈ p.L
  lie_H_E : ⁅H, E⁆ = (2 : ℝ) • E
  lie_H_B : ⁅H, B⁆ = (-2 : ℝ) • B
  lie_E_B : ⁅E, B⁆ = H
  nilpotent : IsNilpotent E
  full : ∀ I : LieIdeal ℝ p.L, (⟨E, E_mem⟩ : p.L) ∈ I → I = ⊤

namespace Triple
variable {p : Model G} (T : Triple p)

def a (t : ℝ) : G := p.exp ⟨_, p.L.smul_mem t T.H_mem⟩
def u (t : ℝ) : G := p.exp ⟨_, p.L.smul_mem t T.E_mem⟩
def lower (t : ℝ) : G := p.exp ⟨_, p.L.smul_mem t T.B_mem⟩

/-- Diagonal at dyadic steps. -/
def aNat (n : ℕ) : G := T.a (n * Real.log 2)

end Triple

end OAI.NumberTheory.Transcendence.Exponential.Flow
