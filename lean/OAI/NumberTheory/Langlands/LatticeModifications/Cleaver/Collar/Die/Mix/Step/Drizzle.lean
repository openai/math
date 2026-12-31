module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Die.Mix.Brew
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Brass
import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Lane.Hub.Cask.RackMark
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Daylight

/-! # A joint peg visit -/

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


variable (d w) in
structure Step where
  s : h.seed
  x : w.px.deck.Line
  y : w.py.deck.Line
  xok : d.kiosk.cx D.left d.margin s (w.px.paid.f.obj x)
  yok : w.Admitted t d.margin y

namespace Step

variable (z : Step d w)

abbrev i : d.xTrip w := ⟨⟨z.s,z.y,z.yok⟩,_,z.xok⟩
abbrev j : d.yTrip w := ⟨⟨z.s,z.x,z.xok⟩,_,z.yok⟩
abbrev joint := packet z.i

abbrev X := w.px.bare.f.obj z.x
abbrev Y := w.py.bare.f.obj z.y
abbrev bill := t.label z.s z.X z.Y

omit [GeneralizedBooleanAlgebra Z] in
lemma cost : z.joint.left.width + z.joint.right.width = z.bill := by
  change (d.kiosk.wx _ _ _).tag.width + (d.kiosk.wy _ _).tag.width = _
  erw [wx_width, wy_width,w.qx.width_match,w.qy.width_match]
  rfl

abbrev B := t.joint z.s z.X z.Y
abbrev vault := d.cellar z.joint
abbrev β := fun m => d.B.beta d.aperture m z.joint
theorem royalty :
    Royalty k.valid.paid.glass t.Ω z.B z.vault (t.recipe.k z.bill z.B) z.β := by
  rw [← z.cost]
  exact k.valid.paid.sale _ _ _ z.xok z.yok (w.qx.yaw _) (w.qy.yaw _)

variable [DayLaw] [Forge.DialLaw] [GridLaw] [Forge.WheelLaw]
    [KrillLaw] [DepositLaw] [DG.RoofLaw] [CastLaw]

-- Composite definitional equalities.
set_option backward.isDefEq.lazyProjDelta false

theorem xBrass :
    Deposit.Brass w.qx (t.inX _ _ (k.xLease z.i.s).here) z.x k.xEye
      (s := (draft k.pair.rox).app z.i.s)
      (Iso.refl _) z.B (crate z.i) z.vault z.β :=
  ⟨k.xHub.sunlit z.i,
    k.xTap.stampReceipt k.xHub (B := d.booth) k.pair.rox z.i⟩

theorem yBrass :
    Deposit.Brass w.qy (t.inY _ _ (k.yLease z.j.s).here) z.y k.yEye
      (s := (draft k.pair.lox).app z.j.s)
      (Iso.refl _) z.B (crate z.j) z.vault z.β :=
  ⟨k.yHub.sunlit z.j,
    k.yTap.stampReceipt k.yHub (B := d.booth) k.pair.lox z.j⟩

end Step

end Mix
end Die
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar
