module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Haze
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Visa
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Stores.Supplies
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jewel.Wool

/-! # Gate pulse through lunar rod -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open scoped Ac
open PIT Supply Filter Cuisine Emission Tube Antennas Gear Stereo ArithmeticShtukas Jewel _root_.CategoryTheory
open scoped Stores

namespace Dock

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {M : Type} [GeneralizedBooleanAlgebra M]
  {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
  {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
  {m : S.Records} {h : Perch x U t.fx t.fy m}
  {p : x.Buttons} {r : Recipe U (x.lamp m) M}
  {H : h.Listed p s σ r}

variable {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
  {n : T.Records} {h' : Perch y V t.fx t.fy n}
  {q : y.Buttons} {r' : Recipe V (y.lamp n) M}
  {H' : h'.Listed q s σ r'}
  {π : U.Branch V} {k : Shift x π y}

variable {d : Unit → ℕ} {u : Lab.Stencil Unit t.fy} {Z : Heart}

lemma viaLevel (a : Pole x U t.fy m d u Z) :
    Jewel.Level (a.flute (visa x U t.fy m true)) :=
  fun _ h => ⟨congrArg Aglet.w (h.2 rfl),congrArg Aglet.width (h.2 rfl)⟩

variable {a : Pole h.ey U t.fy m d u Z} {b : Pole h'.ey V t.fy n d u Z}

abbrev pin (h : Perch x U t.fx t.fy m) := visa h.ey U t.fy m true

variable (H H') in
theorem hatch (Ω : M) {α : h.Y ⟶ h'.Y} {R : Rod.Rule α} {p : Beat a b} (z : Music α R p)
    (reg : (L H).b.Regular (a.flute (pin h)))
    (reg' : (L H').b.Regular (b.flute (pin h')))
    {l l'} (e : h.Moon l) (e' : h'.Moon l')
    {v : h.seed} {v' : h'.seed} {q : h.tX.Packet} {q' : h'.tX.Packet}
    (pulse : Pulse (p.gate (pin h) (pin h'))
      ((car H Ω l).pierY _ v q) ((car H' Ω l').pierY _ v' q')) :
    Nonempty (Cockle (car H Ω l) (car H' Ω l') v q v' q' α R) :=
  let ⟨i,st⟩ := z (visa_ok _ _ _ _ true) (visa_ok _ _ _ _ true)
  ⟨_,_,_,_,_,_,i.A,i.D,reg.high e.root,reg'.high e'.root,st,viaLevel a,viaLevel b,pulse⟩
