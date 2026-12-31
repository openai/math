module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Hatch
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Aloft.Launch
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Fee

/-! # Lunar flight -/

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

namespace Aloft

variable [Stores] (Ω : M) {l : Aglet I} (e : h.Moon l)

include e

theorem liftOff (f : Gear.Fly H H' k) :
    let b := nextMoon f l
    let k' := k.resize h.B h'.B
    h'.Moon b → ∀ (v : h.seed) (v' : h'.seed) w,
      v.grain = (airL f).left w →
      v'.grain = (airL f).right w →
      Cache.Open σ.left (labelX h v (unitX h)) →
      Nonempty (Cockle (car H Ω l) (car H' Ω b)
        v (unitX h) v' (unitX h') f.arr.Y (Rod.Fly k' _)) := by
  intro b k' e' v v' w hv hv' hot
  have on : (L H).On v.grain (unitX h) := ⟨v.grown,hot⟩
  have on' : (L H').On v'.grain (unitX h') := by
    constructor
    · exact v'.grown
    · unfold labelX at hot
      rw [hv] at hot
      rw [hv']
      exact hot
  obtain ⟨_,x⟩ := (DaylightLaw.lighted H Ω).rayX
  obtain ⟨j⟩ := (beamX f).dial x.ok
  obtain ⟨_,y⟩ := (DaylightLaw.lighted H Ω).rayY
  obtain ⟨u⟩ := (beamY f).dial y.ok
  obtain ⟨d⟩ := Soar.drum (c := airL f) (j := j) (l := u) (soundL H) (soundL H')
  let leg := (beamY f).leg

  have song := PipeLaw.music leg u d.transmit d.kite d.kite' H.valid.gy H'.valid.gy
    (DaylightLaw.sunny y.white) d.kite_ok d.kite'_ok leg.allowsFly
  have fair := fairL f y.white j u
  obtain ⟨pulse⟩ := launch f d fair Ω e (P := unitX h) (Q := unitX h')
    (blank f d) rfl on on' hv hv'
  exact hatch H H' Ω song fair.reg fair.reg' e e' pulse
