module

public import OAI.NumberTheory.Vojta.Unbounded.FieldTerms
public import OAI.NumberTheory.Vojta.Statements

@[expose] public section
noncomputable section

open OAI.NumberTheory.Vojta AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Vojta.Unbounded

/-- FK(P), inside E. -/
def pointField {X : Scheme.{0}} {E : Type} [Field E]
    (F : Type) [Field F] [Algebra F E] (P : sp E ⟶ X) : IntermediateField F E :=
  IntermediateField.adjoin F (Set.range
    (Scheme.descResidueField (Scheme.stalkClosedPointTo P)).hom)

/-- Truncated height inequality over a varying base. -/
def RelativeTruncatedHeightInequality : Prop :=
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
            hKD x ≤ count M D.support P + charge F E + η * hL x + C * cost u F

end OAI.NumberTheory.Vojta.Unbounded
