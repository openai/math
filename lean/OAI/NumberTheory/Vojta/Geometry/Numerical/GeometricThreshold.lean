module

public import OAI.NumberTheory.Vojta.Geometry.Exceptional.LogGeneralType
public import OAI.NumberTheory.Vojta.Geometry.Numerical.PseudoeffectiveCone

/-!
# The threshold of Theorem B
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {k : Type} [Field k] {X : Scheme.{0}}

/-- All thresholds in equation (τ) over an algebraically closed base. -/
def thresholds (π : X ⟶ Sp k) (D : Set X) (H : X.Line) : Set ℝ :=
  {t | ∃ (Y : Scheme.{0}) (_ : IsIntegral Y) (_ : Nontrivial Y) (i : Y ⟶ X),
    IsClosedImmersion i ∧ i ⁻¹' badUnion π D ≠ Set.univ ∧
    ∃ (V : Scheme.{0}) (f : V ⟶ Y), Resolves (i ≫ π) (i ⁻¹' D) f ∧
      t = pseudoeffectiveThreshold
        (logCanonical (f ≫ i ≫ π) (f ⁻¹' i ⁻¹' D))
        ((f ≫ i).lineMap H)}

/-- Threshold of Theorem B: infimum of (nonempty) set of thresholds over
the algebraic closure. -/
def tau (π : X ⟶ Sp k) (D : Set X) (H : X.Line) : ℝ :=
  sInf (thresholds (geomπ π) (geomProj π ⁻¹' D) ((geomProj π).lineMap H))

end OAI.NumberTheory.Vojta.Geometry
