module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Die.Mix.Brewer
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Hub.Cask.Vintage
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Protocol

/-! # Brewing twin coupons -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
open PIT Supply Wall Cache Emission Peak Rees Teller _root_.CategoryTheory

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F G : Face} {m : T.Records} {p : x.Wide}
    {r : Roster} {S : Wall.Shape r}
variable [Serre.Available.{0}]
variable {h : Perch x U F G m} {D : Collar h p S}
variable {b : x.Buttons} {n : ℕ → ℕ}
open LongBridge Lane Kiosk

variable {Z : Type}

namespace Die

variable [GeneralizedBooleanAlgebra Z] {t : Trolley h Z}
variable {v : Arena S (x.machine m)}

namespace Mix
variable {d : D.Die t} {w : D.Gears b n} {u : h.Hull Z}
variable (k : d.Mix w u)

include k

theorem accepts {i : Peak.Side} {g : Rees.Deck (passive D.left D.right i)}
    (h : g.Good) :
    (d.kiosk.rack D.left D.right d.margin i g).Valid ∧
    (∀ s : d.kiosk.Source D.A d.B.base d.margin i g, Pays d.B s →
      Nonempty (Oxygen D.A d.B d.aperture s)) := by
  rw [k.margin]
  obtain ⟨v,f⟩ := k.available _ k.radius_pos _ _ h
  exact ⟨v, f ⟨_,k.window⟩⟩

variable [DayLaw] [Forge.DialLaw] [GridLaw] [Forge.WheelLaw]
    [KrillLaw] [DepositLaw] [DG.RoofLaw] [CastLaw]

theorem xTap :
    Hub.Cask d.kiosk D.left D.right d.margin .X w.py.deck D.dx.office d.cellar where
  mask := rfl
  pad := le_rfl
  laws := k.xFits.served.sent.laws
  glow a := (k.valid.lit.x a).1
  flint a := (k.valid.lit.x a).2 (k.xHub.valuable le_rfl a)

theorem yTap :
    Hub.Cask d.kiosk D.left D.right d.margin .Y w.px.deck D.dy.office d.cellar where
  mask := rfl
  pad := le_rfl
  laws := k.yFits.served.sent.laws
  glow a := (k.valid.lit.y a).1
  flint a := (k.valid.lit.y a).2 (k.yHub.valuable le_rfl a)

def pair : Twins d.kiosk D.A d.B d.margin d.aperture w.px.deck w.py.deck :=
  let s := k.yTap.source k.yHub
  let t := k.xTap.source k.xHub
  have l : Pays d.B s := k.yTap.earns k.yHub
  have r : Pays d.B t := k.xTap.earns k.xHub
  ⟨s,t,l,r,((k.accepts w.qx.good.deck).2 _ l).some,
    ((k.accepts w.qy.good.deck).2 _ r).some⟩

theorem both : Kiosk.Both (b := d.B) k.pair.left k.pair.right :=
  choice_both k.xCharge.hinge k.yCharge.ok k.xCharge.ok


end Mix
end Die
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
