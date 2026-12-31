module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Tailor
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Imprint
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Shutter

/-!
# Seed, coin and note of a year
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac

open Supply
open scoped WindowOp
variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {g : Foundry B S}
variable {d : Podium B} {p : Nat.Primes}

attribute [local instance] Podium.minusQ

variable {w : ℝ}

namespace Podium

variable (d)

/-- Minus basis for a word `u`. -/
abbrev step (g : Foundry B S) (u : Sigils) := d.wire (g.lib.v u)

/-- Basis book. -/
abbrev book (g : Foundry B S) := g.lib.map d.wire

abbrev Raw (w : ℝ) (X : B.N) := Sb (d.A.W.eval w (d.emb X))

abbrev PassCut (w : ℝ) (X : B.N) := Sb (win w (d.cast X))

abbrev toll (S : FieldSetup F) (u : Sigils) := Sb (gen _ (d.cast (B.wire S u)))

/-- Active pad. -/
def padRaw (hw : 0 < w) {X : B.N} (Y : B.N) (x : d.Raw w X) : d.Raw w (X ⊗ₒ Y) :=
  ((d.A.R.port hw).sys.pull d.emb).ten.cyl Y x

/-- Active (minus) wage space for a word. -/
abbrev Noise (w : ℝ) (g : Foundry B S) (u : Sigils) :=
  Sb (d.A.op.W.eval w (d.emb.op (g.lib.v u)))

/-- Transfer a coupon to the wage space. -/
def coin (hw : 0 < w) (g : Foundry B S) (u : Sigils) (p : d.PassCut w (B.wire S u)) :
    d.Noise w g u :=
  (d.padRaw hw (g.ribbon.v u).unop (d.R.door.cut hw p)).op


/-- Active minus window. -/
abbrev listen (w : ℝ) : AF d.armor.B.N d.A.op.C := d.A.op.center.W.eval w

/-- Passive minus window. -/
abbrev watch (b : d.R.Back) (w : ℝ) : AF d.armor.B.N d.R.C.op :=
  (d.speaker b).toAF.seq (win w)

end Podium

abbrev shade {s : Script} (r : s.Record) (A : Badges) :=
  A.withZoom r.tray.badgeZoom

namespace Issuer

variable (t : Issuer d) (s : g.Shop)

abbrev script (S : FieldSetup F) := B.script S t.sys

variable (r : (t.script S).Record) (A : Badges)

/-- Seed of a spark. -/
abbrev seed : d.toll S (shade r A) := t.bullet.map (r.plan (shade r A))

/-- Ambient book. -/
abbrev amb (g : Foundry B S) (r : (t.script S).Record) := (g.mill r.tray).b.map d.wire

abbrev chart := (t.costume s).chart r

abbrev send : Mor (d.step g (shade r A)) ((t.chart s r).book.v A) := (t.chart s r).π A

/-- Active kernel. -/
abbrev note (w : ℝ) : d.Noise w g (shade r A) :=
  ((d.listen w).map (t.send s r A)).ker

end Issuer
end OAI.NumberTheory.Langlands.LatticeModifications.Place
