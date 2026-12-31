module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockDefs

/-! # Reachability by recuts and exchanges -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fold

variable {Leg : Type} (J : Leg → Bool)

/-- `none` denotes limiting tag p, with arbitrary recut exponent forgotten;
`some k` denotes the tag F^k β. -/
def limiting (f : Fold Leg) (i : Leg) : Option ℤ :=
  if J i then none else some (f.turn i)

/-- Exchange of two tags distinct in the limit. -/
def Pass (f g : Fold Leg) : Prop :=
  f.turn = g.turn ∧
    ∃ l i j r, f.order = l ++ i :: j :: r ∧ g.order = l ++ j :: i :: r ∧
      f.limiting J i ≠ f.limiting J j

/-- Can transform one order to another by recuts and exchanges of distinct
limiting tags. Used also at finite configurations, by choosing `J` empty. -/
def Reach : Fold Leg → Fold Leg → Prop :=
  Relation.EqvGen (fun f g => Rotate f g ∨ Pass J f g)

namespace Reach

lemma refl (f : Fold Leg) : Reach J f f := Relation.EqvGen.refl _

variable {J} {f g k : Fold Leg}

lemma symm : Reach J f g → Reach J g f := Relation.EqvGen.symm _ _

lemma trans : Reach J f g → Reach J g k → Reach J f k := Relation.EqvGen.trans _ _ _

lemma rotate (h : f.Rotate g) : Reach J f g := Relation.EqvGen.rel _ _ (Or.inl h)

lemma pass (h : Pass J f g) : Reach J f g := Relation.EqvGen.rel _ _ (Or.inr h)

lemma wall (h : f.Wall g) : Reach (fun _ => false) f g := by
  apply pass
  simpa [Wall, Pass, limiting] using h

end Reach

end OAI.NumberTheory.Langlands.LatticeModifications.Fold
