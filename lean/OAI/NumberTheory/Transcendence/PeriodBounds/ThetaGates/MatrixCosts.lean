module

public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Expect

/-!
# Controlled matrices and RMS bills

Small shared vocabulary for the theta matrix, in particular `Bill A c`:
mean-square (logs not centered or rescaled) cost bound for A, witnessed by SVD.
`Tab` does the same for indexed families.

Conventions match `Schanuel.ComplexGL.Basic` and `Schanuel.Spectrum.SingularValues`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates

open scoped BigOperators

abbrev Mat (I : Type*) := Matrix I I ℂ

variable {I J : Type*} [DecidableEq I]

def ctrl (f : I → Mat J) : Mat (I × J) :=
  Matrix.reindex (Equiv.prodComm ..) (Equiv.prodComm ..) (Matrix.blockDiagonal f)

theorem ctrl_apply (f : I → Mat J) (i j : I × J) :
    ctrl f i j = if i.1 = j.1 then f i.1 i.2 j.2 else 0 := rfl

variable [Fintype I]

abbrev perm : Equiv.Perm I →* Mat I := Matrix.permMatrixHom

def Receipt (A : Mat I) (r : I → ℝ) : Prop :=
  ∃ u ∈ unitary (Mat I), ∃ v ∈ unitary (Mat I),
    A = u * Matrix.diagonal (fun i => (Real.exp (r i) : ℂ)) * v

def Bill (A : Mat I) (c : ℝ) : Prop :=
  ∃ r, Receipt A r ∧ (𝔼 i, (r i)^2) ≤ c

def Tab [DecidableEq J] [Fintype J] (a : I → Mat J) (c : ℝ) : Prop :=
  ∃ d : I → ℝ, (∀ i, Bill (a i) (d i)) ∧ (𝔼 i, d i) ≤ c

end OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates
