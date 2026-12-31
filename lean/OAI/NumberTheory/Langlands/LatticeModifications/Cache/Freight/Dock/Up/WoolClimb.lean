module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Hatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Up
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Fee

/-! # Lunar inclusion -/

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

namespace Up

variable {n : S.Records} {r' : Recipe U (x.lamp n) M}
  {H' : (repoint h n).Listed p s σ r'} [Stores]
  (Ω : M) {l : Aglet I} (e : h.Moon l)

include e

theorem slide (b : Board H H') :
    let h' := repoint h n
    h'.Moon l → ∀ (v : h.seed) (v' : h'.seed), v.grain = v'.grain →
    Cache.Open σ.left (labelX h v (unitX h)) →
    Nonempty (Cockle (car H Ω l) (car H' Ω l)
      v (unitX h) v' (unitX h') b.arr.Y (Rod.Row _)) := by
  rintro h' e' v ⟨_,grow⟩ rfl hot
  obtain ⟨_,y⟩ := (DaylightLaw.lighted H Ω).rayY
  obtain ⟨u⟩ := (trainY b).dial y.ok
  obtain ⟨k⟩ := (readyL b).gust Stores.mill.choose_spec
  let leg := (trainY b).leg
  have song := HornLaw.music leg u ((upL b).whistle k) H.valid.gy H'.valid.gy
    (DaylightLaw.sunny y.white) ((upL b).whistles k) leg.allowsRow
  have fair := fairL b y.white u
  have valid : (upL b).n.valid (unitX h) := (unitX h').2
  have i : Climb.Lock valid v.grain (l.root _) :=
    ⟨⟨v.grown,hot⟩,⟨grow,hot⟩,e.root⟩
  exact hatch H H' Ω song fair.reg fair.reg' e e' (Climb.ring k fair i)
