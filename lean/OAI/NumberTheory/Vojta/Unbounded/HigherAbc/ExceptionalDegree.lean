module

public import OAI.NumberTheory.Vojta.Unbounded.HigherAbc.HeightInequality
public import Mathlib.Computability.Partrec

@[expose] public section
namespace OAI.NumberTheory.Vojta.Unbounded

/-- Absolute (F=E) higher abc with a computable degree bound for some
admissible exception. Does *not* assert effectivity of its coefficients or
of the constants in the height inequality. -/
def ComputableExceptionalDegree (n : ℕ) (D : ℕ → ℕ) : Prop :=
  Computable D ∧
    ∀ N : ℕ, 1 ≤ N →
      ∃ P : MvPolynomial (Fin n) ℚ, P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧
        P.totalDegree ≤ D N ∧
        ∀ u : ℝ, 0 < u →
          ∃ C : ℝ, ∀ (E : Type) [Field E] [NumberField E]
            (a : Fin (n + 1) → E),
            ∑ i, a i = 0 →
            (∀ i, a i ≠ 0) →
            MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
              tupleHeight a ≤ (1 + 1 / (N : ℝ)) * radical a + C * cost u E

/-- Especially, for four terms. Cf. lines 5798–5812. -/
def ComputableFourTermDegree : Prop := ∃ D, ComputableExceptionalDegree 3 D

/-- Absolute abc for triples without exception. This is included in
Theorem B; we also want it (for Theorem C) without using Part II. -/
def AbsoluteTriple : Prop :=
  ∀ c : ℝ, 1 < c → ∀ u : ℝ, 0 < u →
    ∃ C : ℝ, ∀ (E : Type) [Field E] [NumberField E] (a : Fin 3 → E),
      ∑ i, a i = 0 →
      (∀ i, a i ≠ 0) →
        tupleHeight a ≤ c * radical a + C * cost u E

end OAI.NumberTheory.Vojta.Unbounded
