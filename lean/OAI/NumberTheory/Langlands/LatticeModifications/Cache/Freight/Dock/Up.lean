module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Towpath
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Climb.Winch
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Stores.Supplies
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Dock.Haze

/-! Boarding. -/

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

open scoped Stores

namespace Up

variable {n : S.Records} {r' : Recipe U (x.lamp n) M}
  {H' : (repoint h n).Listed p s σ r'} (b : Board H H') [Stores]

theorem trainX : Railway s b.arr.X :=
  RailLaw.railway (incl_resize H.valid.layout.xok b.X)

theorem trainY : Railway s b.arr.Y :=
  RailLaw.railway (incl_resize H.valid.layout.yok b.Y)

theorem trainZ : Railway s b.arr.Z :=
  RailLaw.railway (incl_resize H.valid.layout.zok b.X)

abbrev upL : Climb (L H) false :=
  ⟨towerL H,n,r', (L H').b, b.arr.Y, (trainY b).leg⟩

abbrev upR : Climb (R H) true :=
  ⟨towerR H,n,r', (R H').b, b.arr.Z, (trainZ b).leg⟩

omit [Stores] in
include b in
theorem switch : (L H').b.Offers := by
  change Bridges (n.station U t.face) _ t.fx.slots t.fy.slots r' σ.Wide
  rw [H.good.left,H.good.right]
  exact b.switch

theorem readyL : (upL b).Ready :=
  ⟨soundL H, soundL H', rfl, (trainX b).leg.scaled, switch b, b.cross⟩

theorem readyR : (upR b).Ready :=
  ⟨soundR H, soundR H', rfl, (trainY b).leg.scaled, Atoll.Offers.symm (b := (L H').b) (switch b), b.cross⟩

variable {d : Unit → ℕ}

theorem fairL {a} (sun : Gear.White t.fy a) (u : InclDial h.ey U t.fy m n d a) :
    Climb.Fair (c := upL b) u :=
  ⟨readyL b, regL H ((trainY b).leg.pole u) sun (AF.Exact.id _) _,
    regL H' ((trainY b).leg.echo u) sun (AF.Exact.id _) _⟩

theorem fairR {a} (sun : Gear.White t.fx a) (u : InclDial h.ez U t.fx m n d a) :
    Climb.Fair (c := upR b) u :=
  ⟨readyR b, regR H ((plus h).base ((trainZ b).leg.pole u)) sun (AF.Exact.id _) _,
    regR H' ((plus (repoint h n)).base ((trainZ b).leg.echo u)) sun (AF.Exact.id _) _⟩

abbrev axleX : Perch.Core b.arr.X :=
  shaft _ (trainX b).leg.linked (MicLaw.current H'.valid.gx).quiet

theorem axleX_back (k : b.Back) : Perch.Core.Back (axleX b) :=
  shaft_back (TurnLaw.fixture (trainX b).leg.inc
    (incl_resize H.valid.layout.xok b.X) (rev_resize H.valid.layout.xok k.X))

include b in
theorem moon {l} (u : h.Moon l) : (repoint h n).Moon l :=
  ready_includes (trainY b).leg.inc u
