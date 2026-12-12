module

public import OAI.NumberTheory.Vojta.Geometry.Numerical.GeometricThreshold

/-!
# Threshold guarantees for Theorem B
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] {X : Scheme.{0}}

/-- The inner supremum exists in ℝ, and any smaller nonnegative rational coefficient
gives a Q-effective divisor. -/
structure GoodThreshold (L H : X.Line) : Prop where
  isLUB : IsLUB {t : ℝ | 0 ≤ t ∧ numClass L - t • numClass H ∈ pseudoeffective X}
    (pseudoeffectiveThreshold L H)
  qeff (a b : ℕ) (hb : 0 < b)
    (h : (a : ℝ) / b < pseudoeffectiveThreshold L H) :
    QEff (L ^ b / H ^ a)

/-- The infimum exists and is strictly positive; the inner suprema are valid
and nonnegative rational coefficients below the infimum give Q-effective divisors. -/
structure GoodTau (π : X ⟶ Sp k) (D : Set X) (H : X.Line) (t : ℝ) : Prop where
  pos : 0 < t
  isGLB : IsGLB (thresholds π D H) t
  bound {Y : Scheme.{0}} [IsIntegral Y] [Nontrivial Y] (i : Y ⟶ X)
    [IsClosedImmersion i] (hne : i ⁻¹' badUnion π D ≠ Set.univ)
    {V : Scheme.{0}} (f : V ⟶ Y) (hf : Resolves (i ≫ π) (i ⁻¹' D) f) :
    let L := logCanonical (f ≫ i ≫ π) (f ⁻¹' i ⁻¹' D)
    let H' := (f ≫ i).lineMap H
    t ≤ pseudoeffectiveThreshold L H' ∧ GoodThreshold L H'

/-- Threshold theorem under the geometric log-general-type hypotheses. -/
def PositiveGeometricThreshold : Prop :=
  ∀ {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [Nontrivial X]
    (π : X ⟶ Sp k) [GeometricallyIntegral π] [IsProjective π]
    (D : Set X) (_ : IsClosed D) (_ : D ≠ Set.univ) (_ : GeomLogGeneral π D)
    (H : X.Line) (_ : H.IsAmple),
    GoodTau (geomπ π) (geomProj π ⁻¹' D) ((geomProj π).lineMap H) (tau π D H)

end OAI.NumberTheory.Vojta.Geometry
