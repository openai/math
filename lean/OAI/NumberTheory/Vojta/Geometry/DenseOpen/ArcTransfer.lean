module

public import OAI.NumberTheory.Vojta.Geometry.LineBundle.RationalSections
public import OAI.NumberTheory.Vojta.Geometry.LineBundle.Positivity
public import OAI.NumberTheory.Vojta.Geometry.LogDifferential.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Interface for the arcs argument on schemes

On a smooth projective integral variety, a sufficiently negatively twisted
log-cotangent tensor implies Q-effectivity for a twist of a log canonical power.
This interface sits between the creation of such tensors and the abstract
slope/determinant argument via arcs.

The log canonical bundle and the boundary are supplied via data, namely
`K` and a section of a bundle `B`, with local coordinates satisfying
compatibility properties. This is for use on genuine SNC pairs.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MvPolynomial

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen

/-- From a twisted log-cotangent tensor to twisted log canonical power. -/
def ArcGoal : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {Y : Scheme.{0}} [IsIntegral Y]
    (π : Y ⟶ Sp k) [IsProjective π] [Smooth π] (K B H : Y.Line) (σ : Y.Raw)
    (_ : B.Reg σ) (_ : Big H),
    letI := π.spFn.toAlgebra
    ∀ (n : ℕ) (b : Module.Basis (Fin n) Y.Fn Ω[Y.Fn⁄k])
      (c : Y.Fn) (_ : c ≠ 0)
      {Slots : Type} [Fintype Slots] (P : MvPolynomial (Slots × Fin n) Y.Fn) (N a : ℕ)
      (_ : P ≠ 0) (_ : P.totalDegree < a*N)
      (_ : ∀ y : Y,
        ∃ (z : Fin n → Y.Os y) (e : Module.Basis (Fin n) Y.Fn Ω[Y.Fn⁄k]),
          (letI := (π.spOs y).toAlgebra
           letI := (aeval (R := k) z).toRingHom.toAlgebra
           Algebra.FormallyEtale (MvPolynomial (Fin n) k) (Y.Os y)) ∧
          (∀ i, z i ≠ 0) ∧
          Associated (σ y) (∏ i, z i) ∧
          (∀ i, e i = dlog k (Y.toFn y (z i))) ∧
          (∃ s, K.RegAt y s ∧ IsUnit (s y) ∧ Y.atGen s = c * b.det e) ∧
          ∀ m, (aeval (fun ij : Slots × Fin n =>
                ∑ l, C (e.repr (b ij.2) l) * X (ij.1, l)) P).coeff m /
            (H.coeff y)^N ∈ Y.fnLocal y),
      QEff (K^a / H)

end OAI.NumberTheory.Vojta.Geometry.DenseOpen
