module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Strand
public import OAI.NumberTheory.Langlands.AG.ChowPoint
public import OAI.NumberTheory.Langlands.AG.ECy

/-!
Normalization away from zero time.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] {S : Shape R} {O : Layer S} [NeZero O.level]

def Layer.rawClass (O : Layer S) [NeZero O.level] {V : Space R.k}
    (v : V ⟶ O.space) : CH V :=
  ((S.strand _).thenAs (flatOp (v ≫ O.forget))
    (Subsingleton.elim .. : _ = toPt V)).eval (ptClass _)

variable [ChartChow R.k]

def Layer.Flows (O : Layer S) [NeZero O.level] {X : Space R.k}
    (f : X ⟶ O.space) {n} (θ : ECy X n) : Prop :=
  ∀ {V : Space R.k} (v : V ⟶ X), PQPChart v →
    Set.range (ptMap (v ≫ f)) ⊆ O.generic →
    ECy.eval v θ = O.rawClass (v ≫ f)

abbrev Model.Flows {T : Trait S} (M : Model O T) {n} (θ : ECy M.space n) : Prop :=
  O.Flows M.map θ

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
