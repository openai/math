module

public import OAI.NumberTheory.Langlands.TiltOfCp
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Square with priced free quotients

A single meter comparator in algebraic coordinates.
The output slots for carry, helper are C', H'; inputs C, H.
A shear by f sends C into H', sending C' into H.
The two rank-r free quotients over the tilt integers are compared
by f; price in natural log units is the valuation of this determinant.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (AinfC p) V]

local notation "O" => unitBall (Tilt p (Cp p))

/-- Coordinates on one free quotient. -/
structure Gallery (C C' : Submodule (AinfC p) V) (r : ℕ) where
  map : C →ₛₗ[(WittVector.constantCoeff : AinfC p →+* O)] (Fin r → O)
  onto : Function.Surjective map
  le : C' ≤ C
  ker (x : C) : map x = 0 ↔ (x : V) ∈ C'

structure Portico (C H C' H' : Submodule (AinfC p) V)
    (f : V →ₗ[AinfC p] V) (r : ℕ) (price : ℝ) : Prop where
  enter (x : C) : f x ∈ H'
  coords : ∃ (a : Gallery C C' r) (b : Gallery H' H r) (m : Matrix (Fin r) (Fin r) O),
    (∀ x : C, m.mulVec (a.map x) = b.map ⟨_, enter x⟩) ∧
    m.det ≠ 0 ∧ -Real.log ‖m.det‖ = price

end OAI.NumberTheory.Langlands.LatticeModifications
