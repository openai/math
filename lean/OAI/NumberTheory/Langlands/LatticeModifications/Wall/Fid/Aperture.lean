module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Edition

public import OAI.NumberTheory.Langlands.AG.RatFin

/-! An equivalent reading by all point-intersection tests. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space Shape

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  {S : Shape R} {l : ℕ} [NeZero l] {X : Space R.k}

/-- The editing chart around 0, on a small enough open that the
fiber consists of that point only. -/
structure Aperture (f : X ⟶ S.atlas l) (b : Badge S (baseAlg R.k)) (x : pt R.k ⟶ X) where
  L : Space R.k
  i : L ⟶ S.loft l
  o : pt R.k ⟶ L
  g : L ⟶ X
  good : Good L
  chart : OpenImm i
  origin : o ≫ i = S.loftOrigin l
  edit (A : R.Alg) (v : L A) : f.app (g.app v) =
    ((b.map (fromBase A)).act _ (wing_fits ⊤ (i.app v))).low l
  fiber : IsPullback (𝟙 _) o x g

/-- Point-test balance. Intersect c with any test over x.
Read the same number by testing instead on the chart. -/
def Aperture.Hits [Good X] {f : X ⟶ S.atlas l} {b : Badge S (baseAlg R.k)}
    {x : pt R.k ⟶ X} (a : Aperture f b x) (c : ECy X (S.overhead l)) : Prop :=
  have := a.good
  ∀ β : Op x, β.eval (ECy.eval (𝟙 X) c) =
    β.act a.fiber ((R.chartOp _ (a.i ≫ S.loftIncl l)).eval (ptClass _))

/-- This supplement verifies the reading through `Hits`. -/
def ApertureRule (S : Shape R) : Prop :=
  ∀ {l : ℕ} [NeZero l] {X : Space R.k} {f : X ⟶ S.atlas l},
  Cup.Thin (S.gd l) (S.overhead l) f → IrreducibleSpace X.Pt →
  ∀ (b : Badge S (baseAlg R.k)) (x : X (baseAlg R.k)), b.low l = f.app x →
  ∃ _ : Good X,
    PQPChart (𝟙 X) ∧
    Nonempty (Aperture f b (spot x)) ∧
    ∀ c : ECy X (S.overhead l),
    (∀ a : Aperture f b (spot x), edition S f b c ↔ a.Hits c) ∧
    (edition S f b c → ∃ β : Op (spot x), β.eval (ECy.eval (𝟙 X) c) = ptClass _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
