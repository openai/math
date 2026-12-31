module

public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Footprint
public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Petal
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Rise
public import OAI.NumberTheory.Langlands.ChargePull

/-!
# Record-change API for comparisons at a fixed pair of palettes

Change supplies across a comparison which factors via two inclusions into
joint records. Needs compatibility of recipes across both inclusions.
First omission: none of these three record systems need supply a priori
an axiom of rectangular credit (`Punch`) for us to transport the
footprint. Second omission: to compare pairing numbers, we require lit
charges only at endpoints.

The record comparison for each axis is directed as the first of the two
inclusions. Thus e.g. when changing to a larger pad within one pace under
this comparison, the footprint is that of the earlier chamber in the one
on new supplies. This facilitates composing the footprints with entries
to larger palettes using the new supplies.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Single

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open PIT Supply Emission Pair Pair.Illum DG Exchange.Borealis _root_.CategoryTheory
open Cuisine Tide Stereo Filter
open scoped Ac

variable {I : Type} [Serre.Available.{0}]
  {f : Starlight} {U : UFrame I} {Z : Type} [GeneralizedBooleanAlgebra Z]

namespace Stall
variable (S : Stall f U Z)

/-- `Stock` except no `Punch` required. -/
structure Window : Prop where
  inert : f.W.Inert
  sound : S.σ.Sound
  up : S.c.up
  ready : Ready U S.p S.s S.t S.m
  active : Tide.Active S.σ S.m S.r
  high : Async (S.m.station U S.t.face) S.t S.r S.σ.Wide
  good : S.r.Good (S.m.station U S.t.face) S.σ.Wide S.fee

lemma Stock.window {S : Stall f U Z} (h : S.Stock) : S.Window :=
  ⟨h.inert,h.sound,h.up,h.ready,h.active,h.high,h.good⟩

lemma Window.stock {S : Stall f U Z} (h : S.Window) :
    Punch S.t U S.m S.r S.σ.Wide → S.Stock :=
  fun p => ⟨h.inert,h.sound,h.up,h.ready,h.active,h.high,h.good,p⟩

abbrev change (n : f.records I) (r : Recipe U (f.lamp n) Z) : Stall f U Z :=
  { S with m := n, r := r }

abbrev Moves (z : f.records I) (k : Recipe U (f.lamp z) Z) :=
  RiseCross (f.years I) S.t.face S.m z S.σ.Wide S.r k

abbrev MapTo (n : f.records I) (F : Face) :=
  ((f.years I).venue U S.c F S.m).C ⟶ ((f.years I).venue U S.c F n).C

abbrev Step (n z : f.records I) (F : Face) :=
  (bareDepot _ S.c).Step U (f.years I) S.p S.s F S.m n z

variable [Db.Law]

abbrev X := S.left S.t.fx
abbrev Y := S.right S.t.fy

structure Change (n : f.records I) (r : Recipe U (f.lamp n) Z)
    (gx : S.MapTo n S.t.fx) (gy : S.MapTo n S.t.fy) : Prop where
  footprint {e} (x : S.X e) (y : S.Y e)
    (X : (S.change n r).X e) (Y : (S.change n r).Y e) :
    Footprint x y X Y gx gy (S.deal x y) ((S.change n r).deal X Y)
  stock : (S.change n r).Stock → S.Stock
  color (i : IsIso gy) (h : (S.change n r).Stock)
    {e} (x : S.X e) (y : S.Y e)
    (X : (S.change n r).X e) (Y : (S.change n r).Y e)
    {χ ψ} :
    Deal.Lit S.bank X.hall χ → Deal.Lit S.bank Y.hall ψ →
    Deal.Lit S.bank x.hall (gx.pull χ) → Deal.Lit S.bank y.hall (gy.pull ψ) →
    ∀ ω, (S.deal x y).color S.bank ω (gx.pull χ) (gy.pull ψ) =
      ((S.change n r).deal X Y).color S.bank ω χ ψ

end Stall

class RecordChangeAPI : Prop where
  step {I : Type} [Serre.Available.{0}] [Db.Law]
    {f : Starlight} {U : UFrame I} {Z : Type} [GeneralizedBooleanAlgebra Z]
    {S : Stall f U Z} {n r z k} {gx gy} :
    S.Window → (S.change n r).Window → (S.change z k).Window →
    S.Moves z k → (S.change n r).Moves z k →
    S.Step n z S.t.fx gx → S.Step n z S.t.fy gy →
    S.Change n r gx gy
end OAI.NumberTheory.Langlands.LatticeModifications.Single
