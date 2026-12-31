module

public import OAI.NumberTheory.Langlands.Stock.Inert

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Auction
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Doorway
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Ready
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.TideActive

/-!
# Bare auction activation

`Auctioneer.bare` solves Play for any two daylight cameras. Duo viewed
only at the requested high widths.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open Tide Stereo

class Auctioneer : Prop where
  bare {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
    {U : UFrame I} {p : (f.years I).Buttons} {s} {t : Twin} {m : f.records I} {σ : Strait t}
    (re : Ready U p s t m) (inert : f.W.Inert) (ss : σ.Sound)
    {Z : Type} [GeneralizedBooleanAlgebra Z]
    {r : Recipe U (f.lamp m) Z} (act : Tide.Active σ m r) {fee}
    (good : r.Good (m.station U t.face) σ.Wide fee)
    {high : Qty → Prop} (badge : Punch t U m r high)
    {c d : Seal.Mode} (uc : c.up) (ud : d.up)
    {x : StarFinder f U t.fx m c} {y : StarFinder f U t.fy m d}
    {e : Spool f U} (X : Mount e x.focus) (Y : Mount e y.focus)
    {a : (f.bare U t.fx m c).Scope} {b : (f.bare U t.fy m d).Scope}
    (v : a.Open) (w : b.Open)
    (ok : ∀ (i : a.Eye) (j : b.Eye), σ.Wide (i.w+j.w) ∧ high (i.w+j.w)) :
    (auction r (fun q _ _ => fee q) X x.lens v Y y.lens w).Plays (stepBank U _)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
