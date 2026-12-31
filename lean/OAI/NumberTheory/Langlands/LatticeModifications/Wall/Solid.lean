module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trait
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.CenterBasic

/-! # Trait with one tag -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

variable {R : Roster} {S : Shape R}

def Trait.Solid (T : Trait S) : Prop := ∀ i j, T.q i = T.q j

lemma Trait.Solid.pow {T : Trait S} (h : T.Solid) (m : ℕ+) :
    (T.pow m).Solid :=
  fun i j => by simp only [Trait.pow,h i j]

lemma Trait.Solid.eval {T : Trait S} (h : T.Solid) {A : Type} [CommSemiring A]
    [Algebra R.k A] (t : A) (i j : S.Panel) : T.eval t i = T.eval t j :=
  congrArg (Polynomial.aeval t) (h i j)

lemma Shape.Center.panel_nonempty (c : S.Center) : Nonempty S.Panel := by
  by_contra! hempty
  apply c.dim_pos.ne'
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  exact (hempty.false ⟨i,j⟩).elim

/-- A chosen panel. -/
def Shape.Center.peg (c : S.Center) : S.Panel := Classical.choice c.panel_nonempty

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
