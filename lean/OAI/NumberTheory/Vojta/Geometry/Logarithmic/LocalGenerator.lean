module

public import OAI.NumberTheory.Vojta.Geometry.Logarithmic.CanonicalBundle
public import OAI.NumberTheory.Vojta.Geometry.Scheme.FunctionField
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.LinearAlgebra.Determinant

/-!
# Local generators of the log canonical bundle
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Vojta.Geometry

variable {X Y S T : Scheme.{0}}

/-- Étale coordinates whose product cuts out precisely the reduced boundary.
The coordinates other than those required for the boundary will be units at `x`. -/
structure IsLogChart (f : X ⟶ S) (D : Set X) (x : X) {ι : Type} [Fintype ι]
    (z : ι → X.Os x) : Prop where
  chart : f.Chart x z
  eqn : (boundaryIdeal D).stalk x = Ideal.span {∏ i, z i}

open KaehlerDifferential

/-- Dlog determinant gives a local generator, under a fixed choice of identification
of the generic line with the top exterior power of Kähler differentials. -/
def ChartGeneratorThm : Prop :=
  ∀ {k : Type} [Field k] {X : Scheme.{0}} [IsIntegral X]
    {π : X ⟶ Sp k} {D : Set X}, SNC π D →
    letI := π.spFn.toAlgebra
    ∃ (n : ℕ) (b : Module.Basis (Fin n) X.Fn Ω[X.Fn⁄k]) (c : X.Fn),
      (∀ x : X, π.rdim x = n) ∧ c ≠ 0 ∧
      ∀ (x : X) (z : Fin n → X.Os x), IsLogChart π D x z →
      ∃ u : X.Rawˣ, (logCanonical π D).RegAt x u.val ∧
        X.atGen u.val = c * b.det (fun i =>
          (X.toFn x (z i))⁻¹ • KaehlerDifferential.D k X.Fn (X.toFn x (z i)))

end OAI.NumberTheory.Vojta.Geometry
