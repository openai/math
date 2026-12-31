module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Die.Mix.Beryl
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Slide.Sunrise
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Bear
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Spoke.Push
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plant

/-! # Sunrise over the Y-test (S lane) -/

public noncomputable section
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


open Deposit Slide Shuttle
-- Composite definitional equalities
set_option backward.isDefEq.lazyProjDelta false

section

variable {a z : d.yBay w} (f : a ⟶ z)

set_option backward.isDefEq.respectTransparency.types false in
private lemma zero_old (n : f.s = 0) : k.oldY.src.map f = 0 := by
  rw [oldY,ink_move,n]
  simp

private lemma old_cross (e : h.Edge a.s z.s) (eq : catchEdge _ _ e = f.s) :
    k.oldY.src.map f = u.cross e (w.px.bare.f.map f.x) := by
  unfold oldY
  erw [ink_move,← eq]
  rfl

private lemma take_old (e : h.Edge a.s z.s) (eq : catchEdge _ _ e = f.s) :
    ∃ r : h.hedgeY.grove.edge (k.pegY a).1 (k.pegY z).1,
      r.shoot = relay a z e.shoot ((w.qx.gear D.H).move f.x) ∧
      k.oldY.src.map f ≫ (k.fy z).hom =
        (k.fy a).hom ≫ Stand.mapGrain _ _ _ _ _ _ r := by
  rw [k.old_cross f e eq]
  exact k.voucher.moveY (k.xHot a.ok) (k.xHot z.ok) e
    (w.qx.bare.calibrated.go f.x)

end
variable [DayLaw] [Forge.DialLaw] [GridLaw] [Forge.WheelLaw]
    [KrillLaw] [DepositLaw] [DG.RoofLaw] [CastLaw]
    [MintLaw] [BUP.Law] [ResinLaw]

def sunriseY (t₂ : sight k.wallY) :
    Sunrise k.glideY t₂ k.yEye (surge D.dy.metal) t.Ω k.oldY k.newY where
  peg := k.pegY
  f := k.fy
  k _ := Iso.refl _
  rays a := k.raysY a t₂
  via {a z} f := by
    rcases k.yCharge.hinge.split f.s with p | ⟨e,r⟩
    · exact .inl ⟨k.zero_old f p,k.yHub.spoke.pref_zero f p⟩
    obtain ⟨edge,m,eq⟩ := k.take_old f e r
    exact .inr (D.dy.horizontal _ (k.fy a) (k.fy z) _ edge eq
      (k.yHub.spoke.pref_motion f e r edge (by rw [m])))

end Mix
end Die
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
