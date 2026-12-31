module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.Replica
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.RevisionJump
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Tube.Claim

/-! Funicular over a revision pair -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

open Tube Atoll

variable {I J Z : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Type} {l : Filter T} {H : Heart}


variable {x : Wharf K I Z}

structure Funicular (n : x.Next) (l : Filter T) where
  X : x.Buoy l x.identity
  hold : x.Holds X
  tune : n.Match X.score
  c : Fathom (tune.score.flute n.y.identity) n.y.F tune.score.stamp tune.score.stamp'
  wind : n.y.b.monsoon c
  gate : Gate X.base (tune.score.flute n.y.identity).tube
  cover : x.st.TwinCover x.M n.rev

namespace Funicular
variable {n : x.Next} (k : Funicular n l)

abbrev Y : n.y.Buoy l n.y.identity := ⟨k.tune.score,k.c,k.wind⟩

def code {w} (g : x.Grow w) :
    Contract (k.X.ovr.rate w) (k.Y.ovr.rate w) :=
  ⟨fun _ => True, eventually_true _, fun i _ =>
    revisionJump k.cover x.Lamp (k.hold.right g i)⟩

abbrev Sells :=
  ∀ {q p}, x.b.wide q → Ocean x.st q p → ∀ (h : x.st.Holds p) z,
    (revisionJump k.cover x.Lamp h).hom.push (x.r.k q p z) = n.y.r.k q p z

structure Ready [GeneralizedBooleanAlgebra Z] : Prop where
  admits {w} : x.Grow w → n.y.Grow w
  tuned {w} (g : x.Grow w) : Through k.gate k.X.c.moving k.Y.c.moving (k.code g)
  sells : k.Sells
  count : x.b.Counts
  count' : n.y.b.Counts


structure Held (d : Bool) (a : x.Grain) {p} (e : n.valid p) (w : x.Grain) : Prop where
  front : k.X.Nest d a p w
  back : k.Y.Nest d a (n.copy e) w

variable {k} {d : Bool} {a w : x.Grain} {p} {e : n.valid p}

def Held.book (h : k.Held d a e w) :
    Contract (k.X.base.obj (k.X.pool d a p w)) (k.Y.base.obj (k.Y.pool d a (n.copy e) w)) :=
  ⟨fun _ => True, eventually_true _, fun i _ =>
    revisionJump k.cover x.Lamp (h.front.holdPool i)⟩

variable [GeneralizedBooleanAlgebra Z]

theorem Held.earn (ok : k.Ready) (h : k.Held d a e w) :
    Earn (k.X.base.collateral x.r (k.X.due d a p w) _)
      (k.Y.base.collateral n.y.r (k.Y.due d a (n.copy e) w) _) h.book.gross :=
  h.book.earn _ _ (h.front.ocean.mono fun i s _ z => by
    exact (congrArg _ (AF.id_sub _)).trans ((ok.sells s.1 s.2 (h.front.holdPool i) z).trans
      (AF.id_sub _).symm))

