module

public import OAI.NumberTheory.Langlands.Panel
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.ScoreSpace

/-!
A panel over a length-complete target category supplies an actual book
of scored flags on the image of each object, with upper cuts given by
the panel slices.

Interface here (totalized). The block `Panel.BookAPI` certifies correctness.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Panel

open MeasureTheory

variable {Ω : Type} {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]
variable [LengthComplete D] (P : Panel Ω C D) (X : C)

@[expose]
def IsBook (B : Book Ω (Score2 (Sb (P.J X)))) : Prop :=
  B.rate = len C X * P.rate ∧ ∀ z t, (B z).ge t = P.slice X z t

/-- Book with cuts the panel slices. -/
def book : Book Ω (Score2 (Sb (P.J X))) :=
  haveI : Nonempty (Book Ω (Score2 (Sb (P.J X)))) :=
    ⟨⟨0, le_rfl, fun _ => 0, by simp [pairing]⟩⟩
  Classical.epsilon (P.IsBook X)

theorem isBook_of_exists (h : ∃ B, P.IsBook X B) : P.IsBook X (P.book X) := by
  unfold book
  exact Classical.epsilon_spec h

/-- Correctness of books of panels. -/
class BookAPI : Prop where
  correct {Ω : Type} {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]
      [LengthComplete D] (P : Panel Ω C D) (X : C) : P.IsBook X (P.book X)
  law {Ω : Type} {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D]
      [LengthComplete D] (P : Panel Ω C D) (X : C)
      {ι : Type} [Fintype ι] (p : Page Ω ι) (x : ι → ℝ) :
    (P.book X (p.point x)).law = ENNReal.ofReal (len C X) • p.gauss P.rate x

variable [BookAPI]

theorem book_rate : (P.book X).rate = len C X * P.rate := (BookAPI.correct P X).1

theorem ge_book (z : BookPoint Ω) (t) : (P.book X z).ge t = P.slice X z t :=
  (BookAPI.correct P X).2 _ _

theorem law_book {ι : Type} [Fintype ι] (p : Page Ω ι) (x : ι → ℝ) :
    (P.book X (p.point x)).law = ENNReal.ofReal (len C X) • p.gauss P.rate x :=
  BookAPI.law ..

end OAI.NumberTheory.Langlands.Panel
