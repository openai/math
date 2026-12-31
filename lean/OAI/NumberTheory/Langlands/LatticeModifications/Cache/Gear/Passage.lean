module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Piano
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear.Loads
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Nick.Posted

/-! # Gear: travel conclusions -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
open _root_.CategoryTheory DG Emission Supply PIT Cuisine

open Stereo

variable [RoofLaw]

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {M : Type} [GeneralizedBooleanAlgebra M]
    {t : Twin} {σ : Tide.Strait t} {s : ℕ → ℕ}
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {m : S.Records} {h : Perch x U t.fx t.fy m}
    {p : x.Buttons} {r : Recipe U (x.lamp m) M}
variable {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
    {n : T.Records} {h' : Perch y V t.fx t.fy n}
    {q : y.Buttons} {r' : Recipe V (y.lamp n) M}

abbrev safe (H : h.Listed p s σ r) (Ω : M) (l : Aglet I) : Prop :=
  (car H Ω l).Safe

abbrev ready (_ : h.Listed p s σ r) (Ω : M) (ν : Qty) : Prop :=
  h.Ready σ r Ω ν

abbrev rack (H : h.Listed p s σ r) (Ω : M) (l : Aglet I) :=
  (car H Ω l).rack

/-- Parked at a station. -/
structure Park (H : h.Listed p s σ r) (Ω : M) : Prop where
  secure {l} : h.Moon l → safe H Ω l → ready H Ω l.width
  S {l l'} (u : h.Moon l) (u' : h.Moon l') (e : l.width = l'.width)
      (s' : safe H Ω l')
      {d : Unit → ℕ} {a} (v : h.tX.Pencil d a) (g : White t.fx a) :
    ((rack H Ω l).SOn v.arm).Square ((rack H Ω l').SOn v.arm) (𝟙 _) (𝟙 _)
  T {l l' v v'} (u : Load H Ω l v) (u' : Load H Ω l' v')
      (e : total h l v = total h l' v')
      (s : safe H Ω l) (s' : safe H Ω l') :
    ((rack H Ω l).T v).Posted ((rack H Ω l').T v') (𝟙 _) (bridge h) (bridge h)
  fitting {c : Config x} (H' : (refit h c).Listed p s σ r) (grow : x.Growth U h.A c.A)
      {l v} (u : Load H Ω l v)
      (s : safe H Ω l) (s' : safe H' Ω l) :
    ((rack H Ω l).T v).Square ((rack H' Ω l).T v) (fitting h c) (fitting h c)

/-- Travel through a move, with X and Y axes and a Z post on the
T crossing. The S crossing matches some pencils of every bright
daylot. T is compared for any hot unit loads of equal total width. -/
structure Wayfare (H : h.Listed p s σ r) (H' : h'.Listed q s σ r')
    (Ω : M) (A : Arrows h h') : Prop where
  commute : CommSq A.X (bridge h) (bridge h') A.Z
  secure {ν} : ready H' Ω ν → ready H Ω ν
  S {l l'} (u : h.Moon l) (u' : h'.Moon l') (e : l.width = l'.width)
      (s' : safe H' Ω l')
      {L} (g : Ray t.fx s L) :
    ∃ (v : Pens h L) (v' : Pens h' L),
      ((rack H Ω l).SOn v.arm).Square ((rack H' Ω l').SOn v'.arm) A.X (A.Y.diag _)
  T {l l' v v'} (u : Load H Ω l v) (u' : Load H' Ω l' v')
      (e : total h l v = total h' l' v')
      (s : safe H Ω l) (s' : safe H' Ω l') :
    ((rack H Ω l).T v).Posted ((rack H' Ω l').T v') A.X (A.X ≫ bridge h') (bridge h')

abbrev reverse (A : Arrows h h') [IsIso A.X] [IsIso A.Y] [IsIso A.Z] : Arrows h' h :=
  ⟨inv A.X, inv A.Y, inv A.Z⟩

structure Return (H : h.Listed p s σ r) (H' : h'.Listed q s σ r')
    (Ω : M) (A : Arrows h h') : Prop where
  isoX : IsIso A.X
  isoY : IsIso A.Y
  isoZ : IsIso A.Z
  pass [IsIso A.X] [IsIso A.Y] [IsIso A.Z] : Wayfare H' H Ω (reverse A)

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Gear
