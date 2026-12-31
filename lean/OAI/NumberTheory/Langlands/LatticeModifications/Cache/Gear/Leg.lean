module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Bridge
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Perch.Listed
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Connect
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Rise
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Switch
public import OAI.NumberTheory.Langlands.LatticeModifications.Lens.Closed
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare

/-! # Gear: fly and board -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Cuisine

open Filter
open Stereo

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {m : S.Records} {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {r : Recipe U (x.lamp m) M}

section
variable {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
    {n : T.Records} {h' : Perch y V t.fx t.fy n}
    {q : y.Buttons} {r' : Recipe V (y.lamp n) M}
variable {π : U.Branch V} {k : Shift x π y}

/-- Fly along a lens move, simultaneously in all three slots. -/
structure Fly (H : h.Listed p s σ r) (H' : h'.Listed q s σ r') (k : Shift x π y) : Prop where
  X : (k.resize h.A h'.A).Air p q s t.fx m n 1
  Y : (k.resize h.B h'.B).Air p q s t.fy m n 1
  Z : (k.resize h.C h'.C).Air p q s t.fx m n 1
  closed : ∀ᶠ i in U.f, ∀ e, ((k.calendar.scope m n).foot i e).lens.Closed
  cross (g : (k.calendar.harbor t.face m n).Plugged) : Tide.Cross g σ.Wide r r'

variable {H : h.Listed p s σ r} {H' : h'.Listed q s σ r'}

abbrev Fly.arr (_ : Fly H H' k) : Arrows h h' where
  X := (bareDepot K .direct).emit (k.resize h.A h'.A) t.fx m n
  Y := (bareDepot K .direct).emit (k.resize h.B h'.B) t.fy m n
  Z := (bareDepot K .direct).emit (k.resize h.C h'.C) t.fx m n

end

variable {n : S.Records} {r' : Recipe U (x.lamp n) M}

/-- Board via inclusion at fixed configuration. -/
structure Board (H : h.Listed p s σ r) (H' : (repoint h n).Listed p s σ r') : Prop where
  X : x.Incl U p s t.fx m n 1
  Y : x.Incl U p s t.fy m n 1
  cross : Tide.RiseCross x t.face m n σ.Wide r r'
  switch : Tide.Switching (n.station U t.face) t r' σ.Wide

variable {H : h.Listed p s σ r} {H' : (repoint h n).Listed p s σ r'}

abbrev Board.arr (_ : Board H H') : Arrows h (repoint h n) where
  X := (bareDepot K .direct).incl U h.ex t.fx m n
  Y := (bareDepot K .direct).incl U h.ey t.fy m n
  Z := (bareDepot K .direct).incl U h.ez t.fx m n

def Reversible (x : Years K S) (U : UFrame I) (p : x.Buttons)
    (s : ℕ → ℕ) (F : Face) (m n : S.Records) : Prop :=
  ∃ d e, x.Age U p s d F m ∧ x.Age U p s e F n ∧ d ⊆ e ∧
    ∃ a ∈ d, ∀ c ∈ e, c.tempo ≤ a.tempo

/-- Cofinality criterion for moving backward. -/
structure Board.Back (b : Board H H') : Prop where
  X : Reversible x U p s t.fx m n
  Y : Reversible x U p s t.fy m n

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
