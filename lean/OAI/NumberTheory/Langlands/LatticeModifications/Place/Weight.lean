module

public import OAI.NumberTheory.Langlands.Shallow
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Shutter
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Tailor

/-!
# Weight labels and stickers attached to a record (single year)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter LatticeModifications
open scoped Ac

open Supply
variable [Wires.ExtensionKit.{0,0}] [GenericKit.{0}]
variable {B : Backdrop} [QLinear B.N]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {d : Podium B} {g : Foundry B S}
variable (s : g.Shop)
open Podium
attribute [local instance] minusQ

namespace Podium

abbrev Coil (d : Podium B) (g : Foundry B S) (a : Sigils) :=
  d.wire (g.lib.v a)

abbrev Weight (d : Podium B) (g : Foundry B S) (w : Size) :=
  (a : Sigils) → Sb ((d.armor.eye w).eval (d.Coil g a))

abbrev locus (T : Tray) (A : Tokens) := (T.base A).withZoom T.badgeZoom

end Podium
namespace Issuer

variable (i : Issuer d) (r : (Backdrop.script S B i.sys).Record)


abbrev target (A : Tokens) := ((i.costume s).gear r).v (deg A)

abbrev noteBill (A : Tokens) :
    Mor (d.Coil g (locus r.tray A)) (i.target s r A) :=
  (i.costume s).bill r A

def stamp {w} (u : Weight d g w) (A : Tokens) :
    Sb ((d.armor.eye w).eval (i.target s r A)) :=
  ((d.armor.eye w).eval.map (i.noteBill s r A)).push (u (locus r.tray A))

lemma shallow_stamp {v w : Size} {u : Weight d g w} {u' : Weight d g v}
    {h : v ≤ w} (e : ∀ a, d.A.op.Shallow h _ (u a) (u' a)) (A : Tokens) :
    d.A.op.Shallow h _ (i.stamp s r u A) (i.stamp s r u' A) :=
  (e (locus r.tray A)).push (d.armor.B.F.map (i.noteBill s r A))

end Issuer

namespace Podium

variable (b : d.R.Back) (w : Size) {e : Size}

abbrev FieldTag (d : Podium B) (b : d.R.Back) (g : Foundry B S) (e : Size) :=
  (a : Sigils) → (d.locker b e).c.Cut (d.Coil g a)

abbrev dye (u : d.FieldTag b g e) : d.Weight g e :=
  fun a => (d.pay b w e).showCut (u a)


open scoped WindowOp

abbrev shorten (u : d.FieldTag b g e) {v : Size} (h : v ≤ e) : d.FieldTag b g v :=
  fun a => (down ((d.speaker b) (d.Coil g a)) h).push (u a)

abbrev cool (u : d.FieldTag b g e) :=
  ∀ a, (d.gate b).On e.property (u a)

omit [GenericKit] in
lemma shallow_dye {u : d.FieldTag b g e} (p : cool b u) {v : Size} (h : v ≤ e) (a) :
    d.A.op.Shallow h _ (dye b w u a) (dye b w (shorten b u h) a) :=
  (p a).shallow w h

end Podium
end OAI.NumberTheory.Langlands.LatticeModifications.Place
