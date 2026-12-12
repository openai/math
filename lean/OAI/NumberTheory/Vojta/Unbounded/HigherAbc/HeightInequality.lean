module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import OAI.NumberTheory.Vojta.Unbounded.ProjectiveRadical
public import OAI.NumberTheory.Vojta.Unbounded.FieldTerms

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded

/-- Field generated over F by the ratios of coordinates. -/
def ratioField (F : Type) [Field F] {ι E : Type} [Field E] [Algebra F E] (a : ι → E) :
    IntermediateField F E :=
  IntermediateField.adjoin F {x | ∃ i j, a i / a j = x}

/-- Sharp higher abc (Theorem B). -/
def SharpHigherAbc : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧
      P.IsHomogeneous P.totalDegree ∧
      (n = 2 → P = 1) ∧
      ∀ u : ℝ, 0 < u →
        ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
          (a : Fin (n+1) → E),
          ∑ i, a i = 0 →
          (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
          Module.finrank F (ratioField F a) ≤ b →
            tupleHeight a ≤ (1 + ε) * (radical a + charge F E) + C * cost u F

end OAI.NumberTheory.Vojta.Unbounded
