module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Canvas
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Envelope
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Negative
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.SailCross
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Potential
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.FirePush
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.FirePay

/-!
# Ignition and envelopes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

variable (l : L.base.Lenses)

theorem ignite : (L.canvas l).IgniteLaw where
  range_resp h _ x := L.fire_range x h.pos
  mean_resp h _ x := L.fire_mean x h.pos
  resp_mono _ _ := L.fire_mono
  resp_into h k m e _ x := L.fire_into x h.pos k.pos m e
  resp_push h _ _ p x := L.fire_push p x h.pos
  support h _ x Z _ := L.support x h.pos Z
  support_eq h _ x := L.support_eq x h.pos
  cross h _ x _ he := L.cross x h.reg he

theorem envelopes : (L.folio l).Envelopes where
  negative h _ x _ _ := L.negative x l h.pos
  potential {X} h _ x _ he Y _ hs _ z w hw := by
    have k : X.otherMass < w := lt_of_le_of_lt (le_add_of_nonneg_left Y.mass_nonneg) hw
    have g : Y.mass < w := lt_of_le_of_lt (le_add_of_nonneg_right X.otherMass_nonneg) hw
    exact L.potential x z hs ⟨w,X.otherMass_nonneg.trans k.le⟩ h he k g

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
