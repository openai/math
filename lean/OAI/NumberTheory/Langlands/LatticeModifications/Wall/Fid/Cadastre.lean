module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Weight

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space MeasureTheory

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  {S : Shape R}

/-- A criterion for an orientation to represent one marked point.
Used on a closed invariant irreducible orbit X ⊆ framed atlas, through
the (truncate of the) marked chain b. Only l > 0 used. -/
def Cadastre (S : Shape R) :=
  {l : ℕ} → {X : Space R.k} → (X ⟶ S.atlas l) → Badge S (baseAlg R.k) →
  ECy X (S.overhead l) → Prop

/-- Interface with degree integrator; the criterion itself can of course
be given not in terms of that integrator. -/
def Cadastre.Valid (C : Cadastre S) : Prop :=
  ∀ {l : ℕ} [NeZero l] {X : Space R.k} {f : X ⟶ S.atlas l},
    Cup.Thin (S.gd l) (S.overhead l) f → IrreducibleSpace X.Pt →
    ∀ (b : Badge S (baseAlg R.k)) (x : X (baseAlg R.k)), b.low l = f.app x →
    (∃ c, C f b c) ∧ ∀ c, C f b c →
      (S.rawDegree l).mass f c = 1 / R.Haar.real b.stabilizer

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
