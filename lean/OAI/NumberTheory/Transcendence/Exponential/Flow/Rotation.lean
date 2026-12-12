module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Exponential.Flow.Core
public import Mathlib.Analysis.Complex.Circle

/-!
# Algebraic circle actions and rational Lie obstructions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Flow

open Matrix Filter Topology
open scoped Matrix.Norms.Operator

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Subgroup (GL ι ℝ)}

/-- One set of flow parameters. -/
structure Rotation (G : Subgroup (GL ι ℝ)) where
  U : Mat ι
  b : G
  theta : ℝ
  rho : Circle →* G

/-- Functions on the unit circle polynomial over `F` in real coordinates. -/
def circlePolynomial (F : IntermediateField qbar ℂ) : Subalgebra F (Circle → ℂ) :=
  Algebra.adjoin F {fun z : Circle => ((z : ℂ).re : ℂ), fun z : Circle => ((z : ℂ).im : ℂ)}

def MatrixOver (F : IntermediateField qbar ℂ) {j k : Type} (x : Matrix j k ℝ) : Prop :=
  ∀ a b, (x a b : ℂ) ∈ F

/-- Regularity on circle points. For a morphism of real algebraic groups
defined over `F ∩ ℝ` this is the coordinate-ring condition on the matrix
entries (we even allow complex coefficients in `F`). -/
def CircleOver (F : IntermediateField qbar ℂ) (rho : Circle →* G) : Prop :=
  ∀ a b, (fun z => (mat (rho z) a b : ℂ)) ∈ circlePolynomial F

namespace Rotation
variable (R : Rotation G)

/-- Arithmetic conditions. -/
structure Over (F : IntermediateField qbar ℂ) : Prop where
  U : MatrixOver F R.U
  b : MatrixOver F (mat R.b)
  theta : (R.theta : ℂ) ∈ qbar
  rho : CircleOver F R.rho

def g (t : ℝ) : G := R.rho (Circle.exp (R.theta * t)) * R.b

def Z (t : ℝ) : Mat ι := Ad (R.g t)⁻¹ R.U

end Rotation

end

variable {I : Type} {ι : I → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]
  {G : ∀ i, Subgroup (GL (ι i) ℝ)}

scoped instance : LieRing (∀ i, Mat (ι i)) := LieRing.ofAssociativeRing

def IsRatFamily (X : ∀ i, Mat (ι i)) : Prop := ∀ i, IsRatMat (X i)

def lieProduct (p : ∀ i, Model (G i)) : LieSubalgebra ℝ (∀ i, Mat (ι i)) where
  carrier := {X | ∀ i, X i ∈ (p i).L}
  add_mem' hx hy i := (p i).L.add_mem (hx i) (hy i)
  zero_mem' i := (p i).L.zero_mem
  smul_mem' t _ hx i := (p i).L.smul_mem t (hx i)
  lie_mem' hx hy i := (p i).L.lie_mem (hx i) (hy i)

def IsRatLie (L : LieSubalgebra ℝ (∀ i, Mat (ι i))) : Prop :=
  Submodule.span ℝ {X | X ∈ L ∧ IsRatFamily X} = L.toSubmodule

/-- No proper rational Lie subalgebra contains Z(t) for all real t.
Rational means defined over ℚ: the scalar extension of a Lie subalgebra
on the rational points. -/
def NoObstruction (p : ∀ i, Model (G i)) (R : ∀ i, Rotation (G i)) : Prop :=
  ∀ L, L < lieProduct p → IsRatLie L →
    ¬ ∀ t : ℝ, (fun i => (R i).Z t) ∈ L

end OAI.NumberTheory.Transcendence.Exponential.Flow
