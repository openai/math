module

public import OAI.NumberTheory.Vojta.Unbounded.Truncated.HeightInequality
import OAI.NumberTheory.Vojta.Unbounded.Truncated.WeilHeights
import OAI.NumberTheory.Vojta.Unbounded.RelativeJacobian

namespace OAI.NumberTheory.Vojta.Unbounded

open AlgebraicGeometry CategoryTheory

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance high] EuclideanDomain.toNontrivial ValuationRing.isLocalRing

/-- Theorem A. The relative truncated height inequality holds with one exceptional set
for all positive exponents and all Weil height representatives. -/
public theorem relative_truncated_height_inequality :
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (L : X.Modules) (_ : IsLine L) (_ : Big π L)
    (M : CountingModel π) (b : ℕ) (_ : 1 ≤ b) (η : ℝ) (_ : 0 < η),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (hKD hL : AlgPt π → ℝ), Weil (logCanonicalBundle π D) hKD → Weil L hL →
        ∀ u : ℝ, 0 < u →
          ∃ C : ℝ, ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
            [Algebra F E] [Algebra K E]
            (P : Pt π E) (σ : E →ₐ[K] AlgebraicClosure K)
            (x : AlgPt π) (_ : x.val = spMap σ.toRingHom ≫ P.val),
            supp P.val ∉ Z → Module.finrank F (pointField F P.val) ≤ b →
            hKD x ≤ count M D.support P + charge F E + η * hL x + C * cost u F :=
  truncatedHeight_of_relativeJacobian relativeJacobianBound

end OAI.NumberTheory.Vojta.Unbounded
