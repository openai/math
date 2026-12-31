module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Kernel
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Layout
public import OAI.NumberTheory.Langlands.Cloud.Widen

/-! Posing layouts with a specified tray, which need not be definitionally
the tray of the record. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer

open CategoryTheory.Langlands

open scoped WindowOp Ac
open Supply Dust

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {g : Foundry B S}
variable {d : Podium B}
variable (t : Issuer d) (s : g.Shop)
variable (r : (t.script S).Record)
variable {T : Tray}

def scroll (e : r.tray = T) : Chart (g.mill T) d.wire := e ▸ t.chart s r

variable (w : {x : ℝ // 0 < x})

def photograph (e : r.tray = T) : Layout (g.mill T) ((d.armor.port w).pull d.wire) :=
  (t.scroll s r e).layout (d.armor.port w)

variable {s r}

theorem negative (h : d.Charter s) (e : r.tray = T) (sound : r.Sound)
    {a : Badges} (sub : a ⊆ T.badges) :
    d.A.op.spread w (d.wire ((g.mill T).b.v a))
      ((t.photograph s r w e).base a) =
      d.coin w.property g (a.withZoom T.badgeZoom)
        (genRed w.val (t.bullet.map (r.plan _))) := by
  subst T
  exact (Cloud.spread_ker _).trans (t.note_coin h sound sub w.property)

end OAI.NumberTheory.Langlands.LatticeModifications.Place.Issuer
