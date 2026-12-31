module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Passage
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Stairs

/-! # Gear: travel law -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Cuisine

open Stereo

class TravelLaw : Prop where
  moon {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F G : Face} {m : S.Records} {h : Perch x U F G m}
    {p : x.Buttons} {s} {ν} :
    h.ValidAt p s → G.supports ν → ∃ l, h.Moon l ∧ l.width = ν
  park [RoofLaw] {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {m : S.Records} {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {r : Recipe U (x.lamp m) M}
    (H : h.Listed p s σ r) (Ω : M) :
    Park H Ω
  fly [RoofLaw] {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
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
    Wayfare H H' Ω f.arr
  board [RoofLaw] {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {m : S.Records} {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {r : Recipe U (x.lamp m) M}
    {n : S.Records} {r' : Recipe U (x.lamp n) M}
    (H : h.Listed p s σ r) (H' : (repoint h n).Listed p s σ r') (b : Board H H') (Ω : M) :
    Wayfare H H' Ω b.arr
  back [RoofLaw] {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {m : S.Records} {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {r : Recipe U (x.lamp m) M}
    {n : S.Records} {r' : Recipe U (x.lamp n) M}
    (H : h.Listed p s σ r) (H' : (repoint h n).Listed p s σ r') (b : Board H H') (Ω : M) :
    b.Back → Return H H' Ω b.arr

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
