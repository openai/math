module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.GraftAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Handoff
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Shipment.Pass

/-!
# Place quotes and readings
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac
set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

universe u u'

variable {S E R : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
    [Tensor R] [Abel R] [Measured R]
    {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}

variable {v w : Venue.{u} d r} {go : AF v.cat.ac w.cat.ac} {t : Tax R S}

lemma Spread.place_waybill (p : Spread v w go) (P : Price v.cat) (x : Pose t w)
    (hp : P.Display x.price go.untri) :
    Waybill (p.place P x).station x.station go.untri.obj := by
  let g : Shipment (p.place P x).station x.station go := {
    eqw := rfl
    u a := p.seed.app (t a)
    loc := .id E
    rel := .refl _
    read i := p.display x i }
  refine Shipment.Good.waybill (g := g) ⟨AF.scales_id E, hp, ?_⟩
  intro i a
  change _ = aid _ ≫ₐ x.station.real.map ((tRight a).map (aid _)) ≫ₐ _
  erw [Mor.aid_seq, AF.map_aid, AF.map_aid, Mor.aid_seq]
  exact p.place_compare P x i a

lemma GraftAPI.establish : GraftAPI.{u} where
  place_quotes p P x hp _ _ _ h := (p.place_waybill P x hp).quotes h
  place_read p P x _ _ _ q Q y hp hq _ _ _ _ _ _ _ _ h :=
    h.handoff (p.place_waybill P x hp) (q.place_waybill Q y hq)

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
