module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Die.Press
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Reaches.Reach
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Arsenal
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Licenses
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Cart
import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit.Mount
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Die.Press.Clarify
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Die.Press.Clarion

/-! # Printing at reached bays -/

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

namespace Press
variable {d : D.Die t} {q : Duo D.left D.right v} {R : ℚ}
variable (k : d.Press q R)
include k


theorem tempered
    (βx : Cuisine.Tide.Bay F)
    (βy : Cuisine.Tide.Bay G)
    (tx : Reaches q.C d.aperture D.H βx)
    (ty : Reaches q.C d.aperture D.J βy)
    (lx : t.lx = Cache.Open βx)
    (ly : t.ly = Cache.Open βy) :
    d.Tempered := by
  have s := k.ready.fits.saddle
  obtain ⟨_,_,o⟩ := k.roll
  obtain ⟨_,_,g⟩ := o.credit
  constructor
  · rw [lx,k.margin]
    exact fun _ hz => tx.open s.pos_x s.pos k.window (g.basic_left.heading.bright hz).1
  · rw [ly,k.margin]
    exact fun _ hz => ty.open s.pos_y s.pos k.window (g.basic_right.heading.bright hz).1

variable [ArsenalLaw] [DG.RoofLaw] [MintLaw]

theorem issue {u : h.Hull Z}
    (v₀ : Fissure.Licenses)
    (equip : D.Equipped b n)
    (layout : h.Valid U)
    (temper : d.Tempered)
    (col : Collateral t u)
    {e : D.Receivers} (check : e.OK)
    {w : D.Gears b n} (g : w.Ready) :
    Nonempty (Clasp e w t u d.B d.margin d.aperture) := by
  have a := ArsenalLaw.armed equip
  have s := a.file.2.1 w e check
  have p : 0 < d.margin := by
    rw [k.margin]
    exact mul_pos (add_pos k.ready.fits.saddle.pos zero_lt_one) k.positive
  exact a.issue (d := d) col
    ⟨layout,equip,g,temper,k.paying,k.lit v₀ s.1.deck s.2.1.deck,p,
      k.chartered D.dx.metal_good⟩
    check

end Press
end Die
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
