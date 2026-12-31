module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Stamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Viewport

/-! Square for reading a panel in the X direction. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type}
    {t : Trolley h M}

attribute [local irreducible] Rees.Aisle.glance panel DGCat.instCategoryObj
  DGCat.instPreadditiveObj receipt

variable (t) (D : Stand.Gleaner x U m) (n : XNick h M)

/-- Panel seen horizontally. -/
@[instance_reducible]
def portico : Gilt t ⥤ Row M D.metal.C.Obj :=
  panel (sill t) (n.post (lookX h D))

def fare (a : Gilt t) :
    (portico t D n).obj a ≅ ((seedPanel n).obj a.s).map (seeX h D a.x) :=
  receipt (sill t) n (lookX h D) a

lemma fare_square {a b : Gilt t} (g : Shift a b) :
    ((portico t D n).map g.hom).src ≫ (fare t D n b).hom.src =
      (fare t D n a).hom.src ≫ both D
        ((seedPanel n).map (Shuttle.catchEdge a.s b.s g.e)).src g.arrow :=
  post_square h.tX.gen t.HotX g.hom n (lookX h D)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
