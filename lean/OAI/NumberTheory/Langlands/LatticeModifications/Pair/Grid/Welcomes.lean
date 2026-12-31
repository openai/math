module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid

/-!
# Generating positive subobjects
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid

open CategoryTheory.Langlands

open scoped Ac

variable {s : GridShape} {C : TriCat.{0}} {E : Ac.{0}} [Abel E]

/-- A grid welcomes generated subobjects: inside any positive object,
take arrows from any family of positives. If exactness holds on the
spanned subobjects at tests, a positive subobject witnesses that span. -/
def Welcomes (g : Grid s C E) : Prop :=
  ∀ {Y : C.ac} {α : Type} {A : α → C.ac} (f : ∀ i, Mor (A i) Y)
    (W : ∀ l, Sb (g.eval l Y)),
  g.Pos Y → (∀ i, g.Pos (A i)) →
  (∀ l, IsLUB (Set.range fun i => ((g.eval l).map (f i)).range) (W l)) →
  (∀ t, ExactOn (g.edge Y t) (fun n => W (s.atTerm t n))) →
    ∃ X, ∃ m : Mor X Y, g.Mono m ∧ ∀ l, ((g.eval l).map m).range = W l

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid
