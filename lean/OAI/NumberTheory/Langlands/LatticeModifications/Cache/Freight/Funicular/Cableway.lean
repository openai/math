module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Funicular.Held.CableCar
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Wharf.Shuttle

/-! Revision flag moves. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

open Tube Atoll

variable {I J Z : Type} {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {T : Type} {l : Filter T} {H : Heart}

namespace Funicular

variable {x : Wharf K I Z} {n : x.Next} {k : Funicular n l}
variable {d : Bool} {a w : x.Grain} {p} {e : n.valid p}



open Freight.Wharf (belt)

private theorem static_cousin (d : Bool) {a b c} {f : Tape x.M a b}
    {g : Tape (x.M.revise n.rev) a b} (s : Cousin x.st f g) (h : x.st.Holds c) :
    Cousin x.st (static d f c) (static d g c) := by
  cases d
  · exact s.wr h
  · exact s.wl h

private theorem dyn_cousin (d : Bool) {a b c} {f : Tape x.M a b}
    {g : Tape (x.M.revise n.rev) a b} (s : Cousin x.st f g) (h : x.st.Holds c) :
    Cousin x.st (dyn d c f) (dyn (M := x.M.revise n.rev) d c g) := by
  cases d
  · exact s.wl h
  · exact s.wr h

variable [GeneralizedBooleanAlgebra Z] (ok : k.Ready) (h : k.Held d a e w)

theorem carry_belt {b q} {i : n.valid q} (j : k.Held d b i w)
    {f : x.Belt a p b q} {g : n.y.Belt a (n.copy e) b (n.copy i)}
    (sf : k.X.Rolls f) (sg : k.Y.Rolls g)
    (c : Cousin x.st (R := n.rev) (k.X.belt' f) (k.Y.belt' g)) :
    Carry (h.pulse ok).iso (j.pulse ok).iso
      (k.X.base.stroke (toll (belt f) w)) (k.Y.base.stroke (toll (belt g) w)) :=
  (h.flag ok).carry (j.flag ok) (h.front.belt j.front sf) (h.back.belt j.back sg)
    (h.book.carry j.book (track_across ..) (track_across ..) (Eventually.of_forall fun t _ _ =>
      (static_cousin d c (h.front.holdR t)).natural x.Lamp))


theorem carry_haul {v} (j : k.Held d a e v)
    {f : Shoot x.M w v} {g : Shoot n.y.M w v}
    (sf : k.X.Moves f) (sg : k.Y.Moves g)
    (c : Cousin x.st (R := n.rev) f.tape g.tape) :
    Carry (h.pulse ok).iso (j.pulse ok).iso
      (k.X.base.stroke (haul _ f)) (k.Y.base.stroke (haul _ g)) :=
  (h.flag ok).carry (j.flag ok) (h.front.fly j.front sf) (h.back.fly j.back sg)
    (h.book.carry j.book (track_along ..) (track_along ..) (Eventually.of_forall fun t _ _ =>
      (dyn_cousin d ((c.wl k.hold.stamp').wr (Wharf.hold_tick (z := k.X) t)) h.front.holdL).natural
        x.Lamp))

