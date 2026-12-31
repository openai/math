module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.CacheOracle

/-! Synchronizers: agreement at intersections, compatible on moving the sources. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees Stand Limits

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
    (t : Trolley h M)
    (D : Stand.Gleaner x U m)

/-- Change of perspective at an intersection. Only compatibility on
sources after moving *both* coordinates is needed. -/
structure Junction where
  meet {a : Gilt t} {q : Tint t} {r s} (i : LY a r) (j : LX q a.s s) :
    r.map (seeY h D q.val) ≅ s.map (seeX h D a.x)
  comm {a b : Gilt t} {q : Tint t} {r s r' s'}
      {i : LY a r} {j : LX q a.s s} {i' : LY b r'} {j' : LX q b.s s'}
      {g : Shift a b} {u v} :
    MovedY i i' g u → MovedX j j' g.e v →
      (seeY h D q.val).map u ≫ (meet i' j').hom.src =
        (meet i j).hom.src ≫ both D v g.arrow

/-- Condition for building S and synchronizing S with T. -/
structure Relay : Prop where
  junction : Nonempty (Junction t D)
  cash {a b : Gilt t} {r s} (i : LY a r) (j : LY b s) (q : Tint t)
      (u v : r.map (seeY h D q.1) ⟶ s.map (seeY h D q.1)) :
    u.src = v.src → u = v
  move {a b : Gilt t} {r s} (i : LY a r) (j : LY b s) (g : Shift a b) :
    ∃ u, MovedY i j g u

  pass {a b : Gilt t} {r s} (i : LY a r) (j : LY b s) (u) :
    (∀ q : Tint t, (r.map (seeY h D q.1)).Pass (s.map (seeY h D q.1)) ((seeY h D q.1).map u)) →
      r.Pass s u
  faith {a b : Gilt t} {r s} (i : LY a r) (j : LY b s) (u v : r ⟶ s) :
    (∀ q : Tint t, Row.mapHom u (seeY h D q.1) = Row.mapHom v (seeY h D q.1)) → u = v
  quiet {a b : Gilt t} {r s} (i : LY a r) (j : LY b s) :
    r.Across h.Y.NoNeg s
  quietSeen {a b : Gilt t} {r s} (i : LY a r) (j : LY b s) (q : Tint t) :
    (r.map (seeY h D q.1)).Across D.metal.C.NoNeg (s.map (seeY h D q.1))
  detect (y) : (∀ q : Tint t, IsZero ((seeY h D q.1).obj y)) → IsZero y

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
