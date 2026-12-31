module

public import OAI.NumberTheory.Langlands.PriceDefs

/-!
# Pieces approximating one cut

We consider a triangle (`Splinter`) as a cut approximation
with some error in phase bounds (`Band`). These are preordered
by factorization. When errors are small the relation behaves
as a subobject inclusion and there is a numerical degree
strictly increasing for strict inclusions.

These elementary ideas are useful in constructing the limiting
price on a tower with small inter-level errors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory Limits TriCat

variable {C D : TriCat.{0}}

/-- A triangle over fixed `X`. -/
structure Splinter (X : C) where
  A : C
  B : C
  i : A ⟶ X
  q : X ⟶ B
  tri : C.tri i q

namespace Splinter

variable {X : C}

instance : Preorder (Splinter X) where
  le s t := ∃ f : s.A ⟶ t.A, f ≫ t.i = s.i
  le_refl _ := ⟨𝟙 _, by simp⟩
  le_trans := by
    rintro s t u ⟨f, hf⟩ ⟨g, hg⟩
    exact ⟨f ≫ g, by rw [Category.assoc, hg, hf]⟩

lemma le_def (s t : Splinter X) : s ≤ t ↔ ∃ f : s.A ⟶ t.A, f ≫ t.i = s.i :=
  Iff.rfl

/-- Phase bounds on parts. -/
def Band (s : Splinter X) (P : Price C) (a b : ℝ) : Prop :=
  P.High a s.A ∧ P.Low b s.B

/-- Imaginary charge above a threshold. -/
def deg (s : Splinter X) (P : Price C) (p : ℝ) : ℝ :=
  turnIm p (P.Z s.A)

end Splinter
end OAI.NumberTheory.Langlands.Probe
