module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Auctioneer
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Paid
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Pot
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Gadget

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

set_option autoImplicit false
open Tide Stereo

class Salesman : Prop where

  left
    {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
    {U : UFrame I} {p : (f.years I).Buttons} {s} {t : Twin} {m : f.records I} {σ : Strait t}
    (re : Ready U p s t m) (inert : f.W.Inert) (ss : σ.Sound)
    {Z : Type} [GeneralizedBooleanAlgebra Z] {r : Recipe U (f.lamp m) Z}
    (live : Live (m.station U t.face) r σ.Wide)
    (sw : Switching (m.station U t.face) t r σ.Wide)
    {high : Qty → Prop} (badge : Punch t U m r high)
    {τ : XP.Narrow (f.years I)} {k} (back : τ.Backed U t.fx k m p s)
    {fee} (earn : PaidPlan.Earned m t.face σ.Wide σ.left τ k r t.fy fee)
    (cont : ∀ d z, ContinuousOn (fee · d z) {q | Aim σ.Wide σ.left k q d})
    {c d : Seal.Mode} (uc : c.up) (ud : d.up)
    {x : MoonFinder f U t.fx m c τ k}
    {y : StarFinder f U t.fy m d}
    {e : Spool f U} (X : Mount e x.focus) (Y : Mount e y.focus) (l : Lens x.focus)
    {a : (f.paid U t.fx m c τ k).Scope}
    {b : (f.bare U t.fy m d).Scope}
    (v : a.Open) (w : b.Open)
    (ok : ∀ (i : a.Eye) (j : b.Eye),
      Aim σ.Wide σ.left k (i.w+j.w) i.fee ∧ high (i.w+j.w)) :
    (auction r (fun q b _ => fee q b) X l v Y y.lens w).Plays (stepBank U _)
  right
    {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight}
    {U : UFrame I} {p : (f.years I).Buttons} {s} {t : Twin} {m : f.records I} {σ : Strait t}
    (re : Ready U p s t m) (inert : f.W.Inert) (ss : σ.Sound)
    {Z : Type} [GeneralizedBooleanAlgebra Z] {r : Recipe U (f.lamp m) Z}
    (live : Live (m.station U t.face) r σ.Wide)
    (sw : Switching (m.station U t.face) t r σ.Wide)
    {high : Qty → Prop} (badge : Punch t U m r high)
    {τ : XP.Narrow (f.years I)} {k} (back : τ.Backed U t.fy k m p s)
    {fee} (earn : PaidPlan.Earned m t.face σ.Wide σ.right τ k r t.fx fee)
    (cont : ∀ d z, ContinuousOn (fee · d z) {q | Aim σ.Wide σ.right k q d})
    {c d : Seal.Mode} (uc : c.up) (ud : d.up)
    {x : StarFinder f U t.fx m c}
    {y : MoonFinder f U t.fy m d τ k}
    {e : Spool f U} (X : Mount e x.focus) (Y : Mount e y.focus) (l : Lens y.focus)
    {a : (f.bare U t.fx m c).Scope}
    {b : (f.paid U t.fy m d τ k).Scope}
    (v : a.Open) (w : b.Open)
    (ok : ∀ (i : a.Eye) (j : b.Eye),
      Aim σ.Wide σ.right k (i.w+j.w) j.fee ∧ high (i.w+j.w)) :
    (auction r (fun q _ b => fee q b) X x.lens v Y l w).Plays (stepBank U _)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
