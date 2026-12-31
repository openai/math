module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Arsenal
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Rail
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Daylight
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Etching

/-! # A mixture for cutting -/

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

variable (d : D.Die t)

/-- Credentials including chosen collateral, and paid sights. -/
structure Mix (w : D.Gears b n) (u : h.Hull Z) where
  view : Arena S (x.machine m)
  duo : Duo D.left D.right view
  radius : ℚ
  voucher : t.Voucher u
  xEye : D.dx.paidEye
  yEye : D.dy.paidEye
  valid : d.Retained w
  ready : d.kiosk.Ready duo
  available : d.kiosk.Available duo.C D.A d.B
  margin : d.margin = (duo.C + 1)*radius
  window : d.aperture ∈ Rees.Window radius
  collateral : Collateral t u
abbrev xBay (w : D.Gears b n) := Bay d.kiosk D.left D.right d.margin .X w.py.deck
abbrev yBay (w : D.Gears b n) := Bay d.kiosk D.left D.right d.margin .Y w.px.deck

namespace Mix
variable {d : D.Die t} {w : D.Gears b n} {u : h.Hull Z}
variable (k : d.Mix w u)

include k

lemma radius_pos : 0 < k.radius := k.window.1.trans_le k.window.2


lemma xFits : D.dx.Fits b n := k.valid.equipped.1
lemma yFits : D.dy.Fits b n := k.valid.equipped.2

lemma xHot {s} {a : w.px.deck.Line}
    (v : d.kiosk.cx D.left d.margin s (w.px.deck.f.obj a)) :
    t.HotX s (w.px.bare.f.obj a) := by
  unfold cx Rees.Margin at v
  rw [wx_width, wx_yaw, (w.qx.good (H := D.H)).deck.yaw,w.qx.width_match (H := D.H) a] at v
  exact k.valid.tempered.x _ v

lemma yHot {a} (v : w.Admitted t d.margin a) : t.HotY (w.py.bare.f.obj a) := by
  unfold Gears.Admitted Rees.Margin at v
  rw [wy_width,wy_yaw,w.qy.yaw,w.qy.width_match] at v
  exact k.valid.tempered.y _ v

/-- Bare payloads indexed just by pad faces. -/
abbrev xLease (a : d.xBay w) :=
  k.voucher.X a.s _ (k.yHot a.ok)
abbrev yLease (a : d.yBay w) :=
  k.voucher.Y a.s _ (k.xHot a.ok)

end Mix
end Die
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
