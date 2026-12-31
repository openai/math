module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Die.Mixture
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Ink

/-! # Bare payload and pegs -/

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


abbrev pegX (a : d.xBay w) := t.inX _ _ (k.xLease a).here
abbrev pegY (a : d.yBay w) := t.inY _ _ (k.yLease a).here

abbrev fx (a : d.xBay w) := (k.xLease a).iso
abbrev fy (a : d.yBay w) := (k.yLease a).iso

/-- T face on seeds; S on a paid bay. -/
abbrev oldX (_ : d.Mix w u) (a : w.py.deck.Line) :=
  scriptRow (u.T (w.py.bare.f.obj a))

abbrev oldY (_ : d.Mix w u) :=
  ink (d.kiosk.rack D.left D.right d.margin .Y w.px.deck).x.d w.px.bare u.S

set_option backward.isDefEq.lazyProjDelta false

open Cache.Stand

theorem earnsY (a : d.yBay w) (y : h.tY.Packet) (hy : t.HotY y) :
    Earns h.ey U m G t.recipe t.Ω (k.oldY.app a) (k.pegY a)
      (k.fy a).hom y (t.label a.s (w.px.bare.f.obj a.x) y) (t.joint _ _ _) (t.cubeY a.s _ y) := by
  let o := (u.SAt (w.px.bare.f.obj a.x)).eval (h.run.obj a.s)
  have c : k.oldY.app a = o := ink_app ..
  have e : HEq (k.oldY.app a).cash o.cash := by rw [c]
  have hc : (k.oldY.app a).cash = o.cash := eq_of_heq e
  change Earns _ _ _ _ _ _ (Row.mk _ _ (k.oldY.app a).cash) _ _ _ _ _ _
  rw [hc]
  exact (k.yLease a).earns y hy

end Mix
end Die
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
