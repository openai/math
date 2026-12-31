module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Airship.Passage
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.Shuttle

/-! The lens flag is natural for independent movements on the static and dynamic axes. -/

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




variable [GeneralizedBooleanAlgebra Z]
variable (ok : k.Ready) (h : Held d f w)
open Freight.Wharf (belt)

section
variable {b : x.Grain} {b' : y.Grain} {q : x.Parcel} {q' : y.Parcel}
variable {g : k.Leaf b q b' q'} (j : Held d g w)
variable {r : x.Belt a p b q} {s : y.Belt a' p' b' q'} {t : y.Belt a' p' a' p'}

theorem move_belt (fr : k.X.Rolls r) (ft : k.Y.Rolls t) (fs : k.Y.Rolls s)
    (e : Strip.Tolls f g (k.X.belt' r).mx (k.Y.belt' t).mx (k.Y.belt' s).mx) :
    (h.pulse ok).Move (j.pulse ok)
      (toll (belt r) (k.left w)) (toll (belt t) (k.right w)) (toll (belt s) (k.right w)) :=
  (h.flag ok).move (j.flag ok) (h.front.belt j.front fr) (h.back.belt h.back ft)
    (h.back.belt j.back fs) (h.book.draw j.book (track_across ..) (track_across ..)
      (track_across ..) (Eventually.of_forall fun i a b =>
        bazaar_toll k.plug a b (static_toll d e (k.wave w i))))


theorem carry_belt (fr : k.X.Rolls r) (fs : k.Y.Rolls s)
    (e : Strip.Trades f g (k.X.belt' r).mx (k.Y.belt' s).mx) :
    Carry (h.pulse ok).iso (j.pulse ok).iso
      (k.X.base.stroke (toll (belt r) (k.left w))) (k.Y.base.stroke (toll (belt s) (k.right w))) :=
  (h.flag ok).carry (j.flag ok) (h.front.belt j.front fr) (h.back.belt j.back fs)
    (h.book.carry j.book (track_across ..) (track_across ..)
      (Eventually.of_forall fun i a b => bazaar_trade k.plug a b (static_trade d e (k.wave w i))))

end

variable {n : CoreGrain K I} (j : Held d f n)
variable {r : Shoot x.M (k.left w) (k.left n)} {s : Shoot y.M (k.right w) (k.right n)}
variable {t : Shoot y.M (k.right w) (k.right w)}

theorem move_haul (fr : k.X.Moves r) (ft : k.Y.Moves t) (fs : k.Y.Moves s)
    (e : (k.band.seed w).Tolls (k.band.seed n) r.tape.mx t.tape.mx s.tape.mx) :
    (h.pulse ok).Move (j.pulse ok) (haul _ r) (haul _ t) (haul _ s) :=
  (h.flag ok).move (j.flag ok) (h.front.fly j.front fr) (h.back.fly h.back ft)
    (h.back.fly j.back fs) (h.book.draw j.book (track_along ..) (track_along ..)
      (track_along ..) (Eventually.of_forall fun i a b =>
        bazaar_toll k.plug a b (dyn_toll d f ((e.wl k.stamp).wr (k.tick i)))))

