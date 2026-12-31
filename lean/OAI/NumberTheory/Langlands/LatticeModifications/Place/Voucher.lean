module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Podium.Arm
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Back
public import OAI.NumberTheory.Langlands.Low.Door.Recenter
public import OAI.NumberTheory.Langlands.Low.Clef
public import OAI.NumberTheory.Langlands.LatticeModifications.Place.Conductor
import OAI.NumberTheory.Langlands.FunctorStrict

/-!
# Voucher at exact width

Use the gear on minus passive windows in the centred direction. This
does **not** ask Door to be full.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open scoped Ac WindowOp
open Low Mirror Tone

section
variable {N K D : Ac} [Tensor N] [Tensor K] {F G : TFun N K}

def byEq (h : F = G) : TI F G := h ▸ TI.refl F

lemma byEq_inv (h : F = G) (X : N) (w : AF K D) :
    HEq (w.map ((byEq h).app X).inv) (aid (w (G X))) := by
  subst G
  exact heq_of_eq (w.map_aid _)

end

namespace Podium

variable [Wires.ExtensionKit.{0,0}]
  {B : Backdrop} [QLinear B.N] (d : Podium B) (b : d.R.Back)

abbrev speaker : TFun d.armor.B.N (FB d.R.C.op) := b.minus.door.recenter

lemma flip_cast : flip d.cast = d.wire.seq (d.speaker b) := by
  change _ = (d.emb.op.seq d.A.op.intoCenter.F).seq b.minus.door.recenter
  erw [TFun.seq_assoc, b.minus.door.seq_recenter]
  exact flip_seq d.emb d.R.F

variable {w : ℝ} (hw : 0 < w)

abbrev gear := Low.gear (d.speaker b) hw

abbrev clef : Clef (d.gear b hw) d.R.C := Low.clef (d.speaker b) hw


lemma echoes : peer (d.clef b hw) d.wire = d.cast :=
  Low.clef_restrict _ hw _ _ (d.flip_cast b)

def echo : TI (peer (d.clef b hw) d.wire) d.cast := byEq (d.echoes b hw)

lemma echo_inv (X : B.N) :
    (win w).map ((d.echo b hw).app X).inv = aid (win w (d.cast X)) :=
  eq_of_heq (byEq_inv (d.echoes b hw) X (win w))

end Podium
end OAI.NumberTheory.Langlands.LatticeModifications.Place
