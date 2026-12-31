module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Trolley
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Obligation
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Cutout
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Teacup

/-! # Ticket-compatible clasp for annual static cache -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
open PIT Supply Wall Cache Emission Peak Rees Teller _root_.CategoryTheory

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F G : Face} {m : T.Records} {p : x.Wide}
    {r : Roster} {S : Wall.Shape r}
variable [Serre.Available.{0}]
variable {h : Perch x U F G m} {D : Collar h p S}
variable {b : x.Buttons} {n : ℕ → ℕ}

namespace Receivers

variable (e : D.Receivers)

abbrev gx :=
  (D.dx.berth.till e.fx).home.delay F.cone D.X.dir.old

abbrev gy :=
  (D.dy.berth.till e.fy).home.delay G.cone D.Y.dir.old

end Receivers

variable {Z : Type}
namespace Gears
variable (w : D.Gears b n)

/-- The fixed Y ray is admitted by the Kiosk margin. -/
abbrev Admitted (t : Trolley h Z) (c : ℚ) (a : w.py.deck.Line) :=
  Margin D.right c ((h.kiosk t.moon).wy D.right (w.py.paid.f.obj a)).tag

end Gears
variable [DG.RoofLaw]

set_option backward.isDefEq.respectTransparency.types false in
/-- Cleaved renewal coupon, against the requested wages. -/
structure Clasp (e : D.Receivers) (w : D.Gears b n)
    (t : Trolley h Z)
    (u : h.Hull Z)
    (B : Bourse D.left D.right D.dx.paint.bill.studio.heart Z)
    (c j : ℚ) where
  pair : Twins (h.kiosk t.moon) D.A B c j w.px.deck w.py.deck
  both : Kiosk.Both (b := B) pair.left pair.right
  validLeft : ((h.kiosk t.moon).rack D.left D.right c .Y w.px.deck).Valid
  validRight : ((h.kiosk t.moon).rack D.left D.right c .X w.py.deck).Valid
  hot (a) : w.Admitted t c a → t.HotY (w.py.bare.f.obj a)
  sx : pair.SGamma e.gy.rep (cutout w.px.bare e.θy.rep u.S)
  ty (a) : w.Admitted t c a → pair.TGamma e.gx.rep a
    ((u.T (w.py.bare.f.obj a)).post e.θx.rep)

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
