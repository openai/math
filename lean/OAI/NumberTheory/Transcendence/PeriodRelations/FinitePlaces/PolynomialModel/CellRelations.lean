module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel.Basic
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Tests

/-!
# PolynomialModel cell relations

The generators of the effective, pre-ball nullsystem, and their extension
by ball invariance.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel

open CategoryTheory

variable {R : Type} [CommRing R] {p : ℕ} {D : PolynomialModel R p}

/-- Comparison of relative motives for the cut square. -/
abbrev Cut.map {x y : D.A} (s : Cut D x y) : Cell.pair s.i ⟶ Cell.pair s.r :=
  Cell.pairMap _ _ _ _ s.sq.symm

/-- Cell-level test of coinvariants, on cones (rational coefficients). -/
abbrev Splitter.map {q n} (s : Splitter D q n) := Cell.galMap _ _ s.over

inductive Rel : Cell (PolynomialModel R p) → Prop
  | null {D : PolynomialModel R p} (h : Null D) : Rel (Cell.single D)
  | trim {D E : PolynomialModel R p} {f : E ⟶ D} (h : Trim f) : Rel (Cell.pair f)
  | nis {D E : PolynomialModel R p} {f : E ⟶ D} (h : Nis f) : Rel (Cell.pair f)
  | cut {D : PolynomialModel R p} {x y} (s : Cut D x y) : Rel (Cell.cone s.map)
  | split {D : PolynomialModel R p} {q n} (s : Splitter D q n) : Rel (Cell.cone s.map)

inductive RelBall : Cell (PolynomialModel R p) → Prop
  | rel {A} (h : Rel A) : RelBall A
  | ball (D : PolynomialModel R p) :
      RelBall (Cell.pair (CartesianMonoidalCategory.fst D (line R p)))

/-- Ball modulo its unit circle. -/
def twist (R : Type) [CommRing R] (p : ℕ) : Cell (PolynomialModel R p) := Cell.pair (jtorus R p)

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.PolynomialModel
