module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Soar.Tolling
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Stores.Supplies
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Haze
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Towpath

/-! Flight venues. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Tube Antennas Gear Stereo
open _root_.CategoryTheory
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

open scoped Stores
open Soar Haven
namespace Aloft
variable (f : Fly H H' k) [Stores]

omit [Stores] in
private theorem air_issues {F} (a : k.Air p q s F m n 1) :
    ∀ᶠ i in U.f, ∀ e, ((k.calendar.scope m n).foot i e).lens.Issues
      (x i).regionSeed (fun j => (y j).regionSeed) := by
  filter_upwards [a.ignited.stable] with i h
  intro e X Y X' Y' l r v g
  obtain ⟨_,_,_,p,_,t⟩ := h.authority (m i) n e l r v 0 g (Stored.supports_zero ..)
  exact ⟨_,_,p,fun j => ⟨(t j).1,(t j).2.1⟩⟩

abbrev viewX (h : Perch x U t.fx t.fy m) (h' : Perch y V t.fx t.fy n) (k : Shift x π y) :=
  (k.resize h.A h'.A).projector t.fx m n

theorem beamX : Beam s (viewX h h' k) f.arr.X :=
  BeamLaw.beam f.X

abbrev viewY (h : Perch x U t.fx t.fy m) (h' : Perch y V t.fx t.fy n) (k : Shift x π y) :=
  (k.resize h.B h'.B).projector t.fy m n

theorem beamY : Beam s (viewY h h' k) f.arr.Y :=
  BeamLaw.beam f.Y

abbrev viewZ (h : Perch x U t.fx t.fy m) (h' : Perch y V t.fx t.fy n) (k : Shift x π y) :=
  (k.resize h.C h'.C).projector t.fx m n

theorem beamZ : Beam s (viewZ h h' k) f.arr.Z :=
  BeamLaw.beam f.Z

abbrev Xroof (H : h.Listed p s σ r) : Ceiling K I M t.fx t.fy := ceiling (L H)
abbrev Yroof (H : h.Listed p s σ r) : Ceiling K I M t.fy t.fx := ceiling (R H)

abbrev airL : Soar (Xroof H) (Xroof H') false :=
  ⟨towerL H,towerL H',π,k.calendar.harbor t.face m n,f.arr.Y,(beamY f).leg⟩

abbrev airR : Soar (Yroof H) (Yroof H') true :=
  ⟨towerR H,towerR H',π,k.calendar.harbor t.face m n,f.arr.Z,(beamZ f).leg⟩

theorem readyL : Ready (airL f) :=
  ⟨soundL H,soundL H',f.cross _,f.Y.ignited.wide,f.closed,air_issues f.Y⟩

theorem readyR : Ready (airR f) :=
  ⟨soundR H,soundR H',f.cross _,f.Z.ignited.wide,f.closed,air_issues f.Z⟩

variable {ι : Type} [Fintype ι] {D : ι → ℕ} {E : Unit → ℕ}

theorem fairL {a b} (sun : Gear.White t.fy b)
    (j : LensDial (viewX h h' k) D a)
    (u : LensDial (viewY h h' k) E b) :
    Fair (c := airL f) j u :=
  ⟨readyL f, regL H ((beamY f).leg.pole u) sun (airL f).exactL _,
    regL H' ((beamY f).leg.echo u) sun (airL f).exactR _⟩

theorem fairR {a b} (sun : Gear.White t.fx b)
    (j : LensDial (viewY h h' k) D a)
    (u : LensDial (viewZ h h' k) E b) :
    Fair (c := airR f) j u :=
  ⟨readyR f, regR H ((plus h).base ((beamZ f).leg.pole u)) sun (airR f).exactL _,
    regR H' ((plus h').base ((beamZ f).leg.echo u)) sun (airR f).exactR _⟩

abbrev axleX : Perch.Core f.arr.X :=
  axle _ (beamX f).leg.crosses

abbrev nextMoon (_ : Fly H H' k) (l : Aglet I) : Aglet J :=
  ⟨l.w ∘ π.base,l.width⟩

theorem moon {l} (u : h.Moon l) : h'.Moon (nextMoon f l) :=
  ready_rep l (beamY f).leg.emits.admits u
