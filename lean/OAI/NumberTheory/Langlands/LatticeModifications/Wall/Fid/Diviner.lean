module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rate
public import OAI.NumberTheory.Langlands.AG.RatFin
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reframe.Fan
public import OAI.NumberTheory.Langlands.AG.TopAPI

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [Good (pt R.k)] [ChartChow R.k]
  {S : Shape R} {l : ℕ} [NeZero l] {X U : Space R.k}

/-- A chart of actual edits at one root. L over digit space is étale.
Its family in X is lifted to the test domain U in which cycles can
be measured, with unique point over y. -/
structure Chamber (P : Reframe.Raw S l X) (u : U ⟶ X) (y : U (baseAlg R.k)) where
  L : Space R.k
  i : L ⟶ S.loft l
  chart : PQPChart i
  o : pt R.k ⟶ L
  origin : o ≫ i = S.loftOrigin l
  g : L ⟶ U
  edit (A : R.Alg) (v : L A) :
    u.app (g.app v) = P.recover (i.app v) (X.map (fromBase A) (u.app y))
  fiber : IsPullback (𝟙 _) o (spot y) g
  good : Good L

/-- Test all point intersections upstairs in U. -/
def Chamber.Reads [Good U] {P : Reframe.Raw S l X} {u : U ⟶ X} {y : U (baseAlg R.k)}
    (t : Chamber P u y) (z : ECy X (S.overhead l)) (q : ℚ) : Prop :=
  have := t.good
  BFlat (t.i ≫ S.loftIncl l) 0 ∧
  ∀ β : Op (spot y), β.eval (ECy.eval u z) =
    q • β.act t.fiber ((R.chartOp _ (t.i ≫ S.loftIncl l)).eval (ptClass _))

/-- Consequences for one effective point. -/
structure Calibration (S : Shape R) {l : ℕ} [NeZero l] {X : Space R.k}
    (f : X ⟶ S.atlas l) : Prop where
  points : Nonempty (X (baseAlg R.k))
  action : ∃ P : Reframe.Raw S l X, P.Equivariant (S.atlasAct l) f
  badges (x : X (baseAlg R.k)) : ∃ b : Badge S (baseAlg R.k), b.low l = f.app x
  finite (a) : Finite {x // f.app (A := baseAlg R.k) x = a}
  track (b : Badge S (baseAlg R.k)) (x) (e : b.low l = f.app x)
      (P : Reframe.Raw S l X) (h : P.Equivariant (S.atlasAct l) f)
      (A : R.Alg) (v : S.loft l A) :
    f.app (P.recover v (X.map (fromBase A) x)) =
      ((b.map (fromBase A)).act _ (Shape.wing_fits ⊤ v)).low l
  free (b : Badge S (baseAlg R.k)) {a a' : S.Actor ⊤ (baseAlg R.k)} {h h'} :
    b.act a h = b.act a' h' → a = a'
  orbit (P : Reframe.Raw S l X) (h : P.Equivariant (S.atlasAct l) f)
      (x x') (b b' : Badge S (baseAlg R.k)) (e : b.low l = f.app x) (e' : b'.low l = f.app x') :
    ∃ (a : S.Actor ⊤ (baseAlg R.k)) (w : a.Fits 0) (j : R.JAll),
      j • (b.act a w) = b' ∧ P.act (Shape.Actor.lower le_top a) x (w.lower _) = x'
  unit (x) :
    ∃ c : ECy X (S.overhead l), S.wingNumber f c x = 1 ∧
      ∀ z, z = S.wingNumber f z x • c ∧ (z.Effective ↔ 0 ≤ S.wingNumber f z x)
  through (x) : ∃ (U : Space R.k) (u : U ⟶ X), PQPChart u ∧ ∃ y : U (baseAlg R.k), u.app y = x
  chart (P : Reframe.Raw S l X) (h : P.Equivariant (S.atlasAct l) f)
      {U : Space R.k} (u : U ⟶ X) (hu : PQPChart u) (y : U (baseAlg R.k)) :
    ∃ _ : Good U,
      Nonempty (Chamber P u y) ∧
      (∀ (t : Chamber P u y) z q, t.Reads z q ↔ q = S.wingNumber f z (u.app y)) ∧
      (∀ z, S.wingNumber f z (u.app y) =
        localDegree ((u ≫ f) ≫ Shape.wing (f.app (u.app y))) (spot y)
          (ECy.eval u z) ((R.meadowOp _).eval (ptClass _)))

/-- Main calibration criterion, also without properness. -/
def Diviner (S : Shape R) : Prop :=
  ∀ {l : ℕ} [NeZero l] {X : Space R.k} {f : X ⟶ S.atlas l},
    Charted X → DimLE X (S.overhead l) → IrreducibleSpace X.Pt →
    ∀ P : Reframe.Raw S l X, P.Equivariant (S.atlasAct l) f → Calibration S f

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
