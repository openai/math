module

public import OAI.NumberTheory.Langlands.Shape.ShapeBox
public import OAI.NumberTheory.Langlands.AF.Columns

/-!
# Lift columns to a tensor context
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Shape

open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] {s t : Shape} {X Y : s.pos → C}

variable {J : Type*} [Finite J]

/-- Lift a column on one position to the full tensor product. -/
def column (s : Shape) (X : s.pos → C) (i : s.pos) (p : Sb (copies J (X i))) :
    Sb (copies J (s.eval X)) :=
  Shape.rec (motive := fun s =>
      (X : s.pos → C) → (i : s.pos) → Sb (copies J (X i)) → Sb (copies J (s.eval X)))
    (fun _ i => Empty.elim i)
    (fun _ _ q => q)
    (fun s t l r Z j => Sum.casesOn j
      (fun k q => (tRight (t.eval fun i => Z (.inr i))).columns (l (fun i => Z (.inl i)) k q))
      (fun k q => (tLeft (s.eval fun i => Z (.inl i))).columns (r (fun i => Z (.inr i)) k q)))
    s X i p

theorem column_leaf (X : leaf.pos → C) (p : Sb (copies J (X ()))) :
    leaf.column X () p = p := rfl

theorem column_pair_inl (X : (s.pair t).pos → C) (i : s.pos) (p : Sb (copies J (X (.inl i)))) :
    (s.pair t).column X (.inl i) p =
      (tRight (t.eval fun j => X (.inr j))).columns (s.column (fun j => X (.inl j)) i p) := rfl

theorem column_pair_inr (X : (s.pair t).pos → C) (i : t.pos) (p : Sb (copies J (X (.inr i)))) :
    (s.pair t).column X (.inr i) p =
      (tLeft (s.eval fun j => X (.inl j))).columns (t.column (fun j => X (.inr j)) i p) := rfl

end OAI.NumberTheory.Langlands.Shape
