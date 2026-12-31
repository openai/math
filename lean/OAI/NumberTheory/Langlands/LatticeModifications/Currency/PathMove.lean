module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Path
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Spread
public import OAI.NumberTheory.Langlands.LatticeModifications.Single.Footprint
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Prices
public import OAI.NumberTheory.Langlands.ChargePull
import OAI.NumberTheory.Langlands.LatticeModifications.Single.Disclosure
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.GraftAPI.GraftClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Single.FootprintComp

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Emission Supply PIT Pair Pair.Illum DG Exchange.Borealis

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {U : UFrame I}
variable {e : Spool f U} {c : Seal.Mode}
  {F G F' G' : Face} {m n : f.records I}
  {u v u' v' : Qty → Prop} {Z : Type} [GeneralizedBooleanAlgebra Z]
variable (x : Bare e F m c u) (y : Bare e G m c v)
  (X : Bare e F' n c u') (Y : Bare e G' n c v')

variable {x y}

attribute [local instance] GraftAPI.proved

theorem Path.place
    {V W : Venue.{1} e.d (f.zone U)}
    {d : Deal y.hall x.hall Z} {Ω b} (hb : Path x y d Ω b)
    {gx : AF x.hall.cat.ac V.cat.ac} {gy : AF y.hall.cat.ac W.cat.ac}
    {a : Spread x.venue.batch V gx} {a' : Spread y.venue.batch W gy}
    {D : Deal V.hall W.hall Z} (lift : a.Paired a' d.swap.batch D)
    {p : Pose (.id _) V} {q : Pose (.id _) W} (gp : p.Good) (gq : q.Good)
    {k : Imprint p.wire q.wire Z} (pair : p.Paired q k D)
    {χ ψ z} (qx : p.CQuoted (f.bank U) χ) (qy : q.CQuoted (f.bank U) ψ)
    (read : ColorReading p.station q.station k (f.bank U) Ω χ ψ z)
    {Px Py} (px : InTube x Px) (py : InTube y Py)
    (dx : Px.Display p.price gx.untri) (dy : Py.Display q.price gy.untri) :
    Payment x y d (χ ∘ gx.untri.obj) (ψ ∘ gy.untri.obj) ∧
      b (χ ∘ gx.untri.obj) (ψ ∘ gy.untri.obj) = z := by
  have lp := a.place_good Px p dx ⟨x.O.venue.C, inferInstance, rfl⟩ gp
  have lq := a'.place_good Py q dy ⟨y.O.venue.C, inferInstance, rfl⟩ gq
  have h := lift.place Px Py pair
  have lqx := a.place_cquoted Px p dx qx
  have lqy := a'.place_cquoted Py q dy qy
  refine ⟨⟨_,_,_,lp,lq,h,px,py,lqx,lqy⟩, ?_⟩
  have r := hb.pose lp lq h px py lqx lqy
  exact (a.place_color Px p a' Py q dx dy r).unique qx qy read

variable (x y)
open _root_.CategoryTheory Plaza

theorem payment_transfer
    {d : Deal y.hall x.hall Z} {D : Deal Y.hall X.hall Z}
    {gx : x.O.venue.C ⟶ X.O.venue.C} {gy : y.O.venue.C ⟶ Y.O.venue.C}
    [IsIso gx] [IsIso gy]
    (foot : Single.Footprint y x Y X gy gx d D)
    (px : PricesBack x.O.venue X.O.venue gx) (py : PricesBack y.O.venue Y.O.venue gy)
    {Ω b B}
    (hb : Path x y d Ω b) (hB : Path X Y D Ω B)
    {χ ψ χ' ψ'} (cx : IsCharge (C := X.hall.cat) χ') (cy : IsCharge (C := Y.hall.cat) ψ')
    (ex : χ = gx.pull χ') (ey : ψ = gy.pull ψ')
    (pay : Payment x y d χ ψ) :
    Payment X Y D χ' ψ' ∧ b χ ψ = B χ' ψ' := by
  obtain ⟨p,q,k,gp,gq,pair,pp,pq,qx,qy⟩ := pay
  have r := hb.pose gp gq pair pp pq qx qy
  obtain ⟨_,hx,eqx⟩ := pp
  obtain ⟨_,hy,eqy⟩ := pq
  obtain ⟨_,wx,dx⟩ := px.display hx
  obtain ⟨_,wy,dy⟩ := py.display hy
  rw [← eqx] at dx
  rw [← eqy] at dy
  obtain ⟨_,_,lift⟩ := foot.swap.disclose
  obtain ⟨pay,h⟩ := hB.place lift gp gq pair qx qy r ⟨_,wx,rfl⟩ ⟨_,wy,rfl⟩ dx dy
  rw [← cx.inv_pull gx, ← cy.inv_pull gy, ← ex, ← ey]
  exact ⟨pay, h.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
