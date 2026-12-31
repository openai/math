module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Airship

/-! Registry annual agreement -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

open Tube Atoll

variable {I J Z : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Type} {l : Filter T} {H : Heart}

namespace Airship

open Projector

variable {x : Wharf K I Z} {y : Wharf K J Z} {π : x.U.Branch y.U}
variable {P : Projector x.lot y.lot π}
variable {k : Airship P l}
variable {a : x.Grain} {a' : y.Grain} {p : x.Parcel} {p' : y.Parcel} {d : Bool}
variable {w : CoreGrain K I} {f : k.Leaf a p a' p'}



abbrev web (d : Bool) (f : k.Leaf a p a' p') (w : CoreGrain K I) (i : T) :
    Strip k.band (k.X.pool d a p (k.left w) i) (k.Y.pool d a' p' (k.right w) i) :=
  jointStrip d f (k.wave w i)

def Held.book (h : Held d f w) :
    Contract (k.X.base.obj (k.X.pool d a p (k.left w)))
      (k.Y.base.obj (k.Y.pool d a' p' (k.right w))) where
  live i := Wise x.lot (k.X.pool d a p (k.left w) i)
  high := h.front.wise
  act i := bazaar k.plug (web d f w i)

variable [GeneralizedBooleanAlgebra Z] (ok : k.Ready)
include ok

theorem Held.earn (h : Held d f w) :
    Earn (k.X.base.collateral x.r (k.X.due d a p (k.left w)) _)
      (k.Y.base.collateral y.r (k.Y.due d a' p' (k.right w)) _) h.book.gross := by
  apply h.book.earn
  filter_upwards [h.cost,h.front.ocean] with i e ⟨wide,_,_,_,g⟩
  intro b z
  have s := ok.cross (web d f w i) wide g b z
  unfold collateral
  rw [← e]
  exact s

