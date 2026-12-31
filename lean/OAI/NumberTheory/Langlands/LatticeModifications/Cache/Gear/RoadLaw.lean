module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Leg
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Powered

/-! # Travel geometry -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Antennas

open Cuisine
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

structure Road (A : Arrows h h') (back : Prop) : Prop where
  X : Reach A.X
  Y : Reach A.Y
  Z : Reach A.Z
  commute : CommSq A.X (bridge h) (bridge h') A.Z
  iso : back → IsIso A.X ∧ IsIso A.Y ∧ IsIso A.Z

class RoadLaw : Prop where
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
    (H : h.Listed p s σ r) (H' : h'.Listed q s σ r') (f : Fly H H' k) :
    Road f.arr False
  board {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {m : S.Records} {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {r : Recipe U (x.lamp m) M}
    {n : S.Records} {r' : Recipe U (x.lamp n) M}
    (H : h.Listed p s σ r) (H' : (repoint h n).Listed p s σ r') (b : Board H H') :
    Road b.arr b.Back

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
