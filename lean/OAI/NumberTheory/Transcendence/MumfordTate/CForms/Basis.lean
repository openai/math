module

public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Groups.Affine.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Full rank-two comparison matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms

open Groups Matrix

abbrev kappa : GalC := Complex.conjAe.toRingEquiv

variable {ι : Type}

/-- A two-element basis of a subspace, written as columns of a matrix. -/
structure PlaneBasis (V : Submodule ℂ (ι → ℂ)) (b : Matrix ι (Fin 2) ℂ) : Prop where
  inj : Function.Injective b.mulVec
  range : b.mulVecLin.range = V

variable [DecidableEq ι] [Fintype ι]

/-- Real Frobenius, as read off from the full comparison over ℚ.
In geometry over ℚ this agrees with the rational topological operator. -/
def kappaJump (P : GL ι ℂ) : GL ι ℂ :=
  P⁻¹ * twist kappa P

/-- The KS plane is specified as the span of the class v of the modular form
and its image under real Frobenius. -/
def planeOf (P : GL ι ℂ) (v : ι → ℂ) : Submodule ℂ (ι → ℂ) :=
  Submodule.span ℂ {v, (kappaJump P).val *ᵥ v}

/-- A rank-two comparison matrix for the plane V.

The columns of b give a basis in algebraic Betti coordinates; the columns of
d give one in algebraic de Rham coordinates, since the square commutes.
Rationality over qbar formulated here via the field automorphism criterion.
Matrices act on columns; direction Betti to de Rham. -/
def PeriodFor (P : GL ι ℂ) (V : Submodule ℂ (ι → ℂ)) (p : GL (Fin 2) ℂ) : Prop :=
  ∃ b d : Matrix ι (Fin 2) ℂ, IsRationalPoint qbar b ∧ IsRationalPoint qbar d ∧
    PlaneBasis V b ∧ P.val * b = d * p.val

end OAI.NumberTheory.Transcendence.MumfordTate.CForms
