module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Loads
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Journey

/-! # Gear: tickets for journeys -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Cuisine

open Stereo

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {m : S.Records} {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {r : Recipe U (x.lamp m) M}
variable {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
    {n : T.Records} {h' : Perch y V t.fx t.fy n}
    {q : y.Buttons} {r' : Recipe V (y.lamp n) M}

/-- Stationary tickets.

For S, comparing moons of equal width on the *same* pencil.
For T, comparing any unit loads of equal total width, via enlargement posts.
-/
structure OwnTicket (H : h.Listed p s σ r) (Ω : M) : Prop where
  S {l l'} (u : h.Moon l) (u' : h.Moon l') (e : l.width = l'.width)
      {d : Unit → ℕ} {a} (v : h.tX.Pencil d a) (bright : (car H Ω l).Bright v) :
    Nonempty ((car H Ω l).JourneyS (car H Ω l') (𝟙 _) (𝟙 _) (𝟙 _) v v)
  T {l l' v v'} (u : Load H Ω l v) (u' : Load H Ω l' v')
      (e : total h l v = total h l' v') :
    Nonempty ((car H Ω l).JourneyT (car H Ω l') (𝟙 _) (bridge h) (bridge h) v v')
  fitting {c : Config x} (H' : (refit h c).Listed p s σ r) (grow : x.Growth U h.A c.A)
      {l v} (u : Load H Ω l v) :
    Nonempty ((car H Ω l).JourneyT (car H' Ω l) (fitting h c) (fitting h c) (𝟙 _) v v)

/-- Tickets relating two specific carts. -/
structure TicketsAt (H : h.Listed p s σ r) (H' : h'.Listed q s σ r')
    (Ω : M) (A : Arrows h h') (back : Prop) (l : Aglet I) (l' : Aglet J) : Prop where
  S {L : Daylot Unit} (g : Ray t.fx s L) :
    ∃ (v : Pens h L) (v' : Pens h' L)
      (j : (car H Ω l).JourneyS (car H' Ω l') A.X A.Y (𝟙 _) v v'),
      back → Perch.Core.Back j.k
  T {ν} (w : t.fy.supports ν) (g : Open σ.right (l.width + ν)) :
    ∃ v v', Load H Ω l v ∧ Load H' Ω l' v' ∧ width h v = ν ∧ width h' v' = ν ∧
      Nonempty ((car H Ω l).JourneyT (car H' Ω l') A.X (bridge h ≫ A.Z) (bridge h') v v')

/-- Tickets: any starting moon can be matched. -/
def Tickets (H : h.Listed p s σ r) (H' : h'.Listed q s σ r')
    (Ω : M) (A : Arrows h h') (back : Prop) : Prop :=
  ∀ {l}, h.Moon l → ∃ l', h'.Moon l' ∧ l.width = l'.width ∧ TicketsAt H H' Ω A back l l'

class TicketLaw : Prop where
  own {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {m : S.Records} {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {r : Recipe U (x.lamp m) M}
    (H : h.Listed p s σ r) (Ω : M) :
    OwnTicket H Ω
  fly {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {m : S.Records} {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {r : Recipe U (x.lamp m) M}
    {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
    {n : T.Records} {h' : Perch y V t.fx t.fy n}
    {q : y.Buttons} {r' : Recipe V (y.lamp n) M}
    {π : U.Branch V} {k : Shift x π y}
    (H : h.Listed p s σ r) (H' : h'.Listed q s σ r') (f : Fly H H' k) (Ω : M) :
    Tickets H H' Ω f.arr False
  board {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {m : S.Records} {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {r : Recipe U (x.lamp m) M}
    {n : S.Records} {r' : Recipe U (x.lamp n) M}
    (H : h.Listed p s σ r) (H' : (repoint h n).Listed p s σ r') (b : Board H H') (Ω : M) :
    Tickets H H' Ω b.arr b.Back

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
