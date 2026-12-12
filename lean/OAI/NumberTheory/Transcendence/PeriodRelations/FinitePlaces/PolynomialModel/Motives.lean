module

public import OAI.NumberTheory.Transcendence.PeriodRelations.LocalMotives.Twist
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.CellRelations
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Points

/-!
# Motives on polynomial models

The PolynomialModel presentation (analytic boundary motives via tubes). We also formulate a detection lemma for showing
a family generates the effective pre-ball Verdier quotient.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel

open CategoryTheory LocalMotives

/-- Motives on models. Ball invariance. Twist `𝟙(1)` normalized so ball
modulo circle is twist shifted by 2. Stabilize by inverting this twist as usual. -/
def theory (R : Type) [CommRing R] (p : ℕ) : Theory (PolynomialModel R p) :=
  ⟨RelBall, (twist R p).shift (-2)⟩

/-- Vanishing test for any further effective quotient killing at least
the pre-ball relations: if every post point lifts through a model map
which is zero in this quotient, then the quotient is trivial. -/
def GenerationTest : Prop :=
  ∀ {R : Type} [CommRing R] {p : ℕ}, Ground R p →
    ∀ (N : Cell (PolynomialModel R p) → Prop), (∀ A, Rel A → V.Null N A) →
      (∀ (P : Post R p) (D : PolynomialModel R p) (x : P.Pt D),
        ∃ (E : PolynomialModel R p) (f : E ⟶ D) (y : P.Pt E),
          y.comp f.algh = x ∧ (Q N).map (Cell.singleMap f) = 0) →
      ∀ A, V.Null N A

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel
