module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Diviner
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Weight

/-!
# Calibrating at a mark via ordinary point tests

A leaf stage projects to a thin raw orbit carrying the
"one copy" cycle (use Protractor). Test at a marked point,
after restricting a chart so that only the point of interest
lies over the orbit point. Then the Diviner multiplicity is
the coefficient relating the two point intersections.
Applies also for the leaf stages over a layer / the raw atlas.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid

open AG Space _root_.CategoryTheory

variable {R : Roster}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]

/-- Determine multiplicity by ratio of point intersections. -/
structure ReadsVia (S : Shape R) {l : ℕ} [NeZero l] {X A : Space R.k} [Good A]
    (f : X ⟶ S.atlas l) (g : X ⟶ A) (x : X (baseAlg R.k))
    (c : ECy A (S.overhead l)) : Prop where
  through : ∃ (U : Space R.k) (_ : Good U) (u : U ⟶ X) (y : U (baseAlg R.k)),
    PQPChart u ∧ u.app y = x ∧
      IsPullback (𝟙 _) (spot y) (spot (g.app x)) (u ≫ g)
  nonzero : ∃ β : Op (spot (g.app x)), β.eval (ECy.eval (𝟙 _) c) ≠ 0
  test {U : Space R.k} [Good U] {u : U ⟶ X} {y : U (baseAlg R.k)}
    (chart : PQPChart u) (over : u.app y = x)
    (s : IsPullback (𝟙 _) (spot y) (spot (g.app x)) (u ≫ g))
    (z : ECy X (S.overhead l)) (β : Op (spot (g.app x))) :
    β.act s (ECy.eval u z) = S.wingNumber f z x • β.eval (ECy.eval (𝟙 _) c)

def Relay (S : Shape R) : Prop :=
  ∀ {l : ℕ} [NeZero l] {X : Space R.k} (f : X ⟶ S.atlas l),
  Charted X → DimLE X (S.overhead l) → IrreducibleSpace X.Pt → Calibration S f →
  ∃ (A : Space R.k) (_ : Good A) (g : X ⟶ A) (i : A ⟶ S.atlas l),
    PQPChart (𝟙 A) ∧
    Cup.Thin (S.gd l) (S.overhead l) i ∧ IrreducibleSpace A.Pt ∧
    g ≫ i = f ∧
    ∀ (b : Badge S (baseAlg R.k)) (x), b.low l = f.app x →
      ∃ c, (S.rawDegree l).mass i c = 1 / R.Haar.real b.stabilizer ∧ ReadsVia S f g x c

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
