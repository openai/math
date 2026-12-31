module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Stock
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Clasp
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Cask
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Royalty
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Booth
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.DuoPass

/-! # A die to cut the clasp -/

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

variable (D) in
structure Die (t : Trolley h Z) where
  dial : WheelDial U (x.wide p m).lamp
  booth : Booth Z dial D.left D.right
  margin : ℚ
  aperture : ℚ
  curtain : Curtain (x.wide p m).lamp (x.lamp m)

namespace Die

variable {t : Trolley h Z} (d : D.Die t)

-- Need t parameter in w
abbrev kiosk (_ : D.Die t) := h.kiosk t.moon

abbrev cellar : Cellar D.left D.right (x.wide p m).lamp :=
  fun a => (d.booth.chest a).vault

/-- Margin always earns the bare slot lease. -/
structure Tempered : Prop where
  x (z : Qty) : D.left.edict.head.live (z - d.margin • F.extend D.H) 0 → t.lx z
  y (z : Qty) : D.right.edict.head.live (z - d.margin • G.extend D.J) 0 → t.ly z

abbrev xTrip (w : D.Gears b n) :=
  TripLog d.kiosk D.left D.right d.margin .X w.py.deck
abbrev yTrip (w : D.Gears b n) :=
  TripLog d.kiosk D.left D.right d.margin .Y w.px.deck

structure Lit (w : D.Gears b n) : Prop where
  x (a : d.xTrip w) :
    Gleams (d.cellar (packet a)) U (packet a).box ∧
    (Valuable D.left.edict.st D.left.edict.head (localSheet a) →
      Flint (Hub.cellarAt D.dx.office a) (d.cellar (packet a)) U (crate a))
  y (a : d.yTrip w) :
    Gleams (d.cellar (packet a)) U (packet a).box ∧
    (Valuable D.right.edict.st D.right.edict.head (localSheet a) →
      Flint (Hub.cellarAt D.dy.office a) (d.cellar (packet a)) U (crate a))

variable [GeneralizedBooleanAlgebra Z]

abbrev B := d.booth.bourse t.Ω

def Sale (g : Cuisine.Quest.Glass U d.curtain) (a : Bracket D.left D.right) :=
  Royalty g t.Ω a.box (d.cellar a)
    (t.recipe.k (a.left.width + a.right.width) a.box) (fun k => d.B.beta d.aperture k a)

structure Paid : Prop where
  glass : Cuisine.Quest.Glass U d.curtain
  sale (s : d.kiosk.Seed) (a : D.left.edict.Packet) (b : D.right.edict.Packet) :
    d.kiosk.cx D.left d.margin s a → d.kiosk.cy D.right d.margin s b →
    a.val.tag.yaw = 0 → b.val.tag.yaw = 0 → d.Sale glass (d.kiosk.lot D.left D.right s a b)
/-- Enrolled in the kiosk by a Duo and the aperture/window rule. -/
def Chartered :=
  ∃ (v : Arena S (x.machine m)) (q : Duo D.left D.right v) (r : ℚ),
    d.kiosk.Ready q ∧
    d.kiosk.Available q.C D.A d.B ∧
    d.margin = (q.C + 1)*r ∧ d.aperture ∈ Rees.Window r

/-- Mid-level criterion for Clasp apart from temperature-independent
unary filing and bare voucher. -/
structure Retained (w : D.Gears b n) : Prop where
  layout : h.Valid U
  equipped : D.Equipped b n
  ready : w.Ready
  tempered : d.Tempered
  paid : d.Paid
  lit : d.Lit w
  margin : 0 < d.margin
  chartered : d.Chartered

end Die
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
