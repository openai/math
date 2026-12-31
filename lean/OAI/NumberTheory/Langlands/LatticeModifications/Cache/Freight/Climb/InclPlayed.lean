module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Climb
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Funicular.Cableway

/-! Running the tower lift; pair and flutes. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Tube Antennas
open _root_.CategoryTheory

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}] {I M : Type}
  {x : Wharf K I M} {d : Bool}

namespace Climb
open Wharf Rig

variable {c : Climb x d} {D : Unit → ℕ} {s : Lab.Stencil Unit x.G}
variable (l : InclDial c.r.yrs x.U x.G x.m c.m D s) (h : c.Gust)

abbrev score : x.Score (atTop (α := Unit → ℚ)) where
  stamp := initL x
  stamp' := initR x
  tick := l.src.tick
  ok f := visa c.r.yrs x.U x.G x.m true f

abbrev partner : c.n.Match (score l) where
  tick i := (l.tgt.tick i).2
  ok f := visa c.r.yrs x.U x.G c.m true f

abbrev west : c.r.Set (score l) x.identity where
  pair := c.r.toRig.stop
  board := tuned_boards c.r.e (c.leg.pole l) true
  ok := AF.Exact.id _

abbrev east : c.r'.Set (partner l).score c.y.identity where
  pair := h.pair
  board := tuned_boards c.r'.e (c.leg.echo l) true
  ok := AF.Exact.id _

abbrev play : Funicular c.n (atTop (α := Unit → ℚ)) where
  X := (west l).buoy
  hold := holds at_init.stamped
  tune := partner l
  c := (east l h).fathom
  wind := (east l h).buoy.wind
  gate := ⟨fun {_ _} => (c.leg.beat l (c.whistle h)) _ _⟩
  cover := c.cover

omit [Serre.Available] in
private theorem erase {C : Ac} {X Y : C} {f : Mor X X} (e : f = aid X) (g : Mor X Y) :
    f ≫ₐ g = g := by simp [e]

variable [GeneralizedBooleanAlgebra M]

theorem Ready.playable (g : c.Ready) : (play l h).Ready where
  admits := c.rises
  tuned {w} u i a :=
    Gate.can u (c.rises u)
      (InclLeg.Chime.hear (g := c.leg) (l := l) (k := c.whistle h)
        ⟨w,c.r.e.valid.mpr u⟩ i <| a.mono fun t b =>
          (b trivial).trans (erase (kick_rest x.U x.Lamp (initR x).batch w.box
            (l.src.tick t).val.box).1 _))
  sells := fun u ⟨_,_,_,o⟩ k => g.cross u o ((revision_value c.cover k).mono
    fun i e => congrArg (x.Lamp i).eval.obj e)
  count := g.left.count
  count' := g.right.count
